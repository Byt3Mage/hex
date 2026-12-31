//! Where values are: the places of a body, and how they are read and written.

use std::rc::Rc;

use hex_syntax::index::Idx;

use super::{Got, Loc, Lower, Lowered, Spot, failure, near, tag_kind};
use crate::{
    eval::{
        Undefined, Why,
        code::{Class, Computed, Copying, Failure, Kind, Memory, Op, R, Side},
        homes::Home,
        info::{self, Bits, Form, Info},
        pointer::{Pointer, To},
    },
    mir::{
        ConstKind, ConstSlot, LocalId, Operand, PlaceId, Step,
        instance::{self, Code, Glue, Target},
    },
    types::ty::TyKind,
};

impl Lower<'_> {
    // ---------------------------------------------------------------------
    // Places

    pub fn home(&self, local: LocalId) -> Spot {
        Spot::at(match self.homes.locals[local.index()] {
            Home::Nothing => Loc::Nothing,
            Home::Registers(first) => Loc::Registers(first as R),
            Home::Memory { at, block } => Loc::Own { at, block: block.map(|block| (block, at)) },
        })
    }

    /// Whether a pointer may be to what is in the place.
    pub fn is_seen(&self, place: PlaceId) -> bool {
        match self.roots[place.index()] {
            Some(local) => matches!(self.homes.locals[local.index()], Home::Memory { block: Some(_), .. }),
            None => true,
        }
    }

    /// The `usize` in the local
    pub fn index(&mut self, local: LocalId) -> R {
        match self.home(local).loc {
            Loc::Registers(register) => register,
            _ => self.load_number(self.home(local), Kind::U64),
        }
    }

    pub fn place(&mut self, place: PlaceId) -> Lowered<Spot> {
        let own = self.instance.body()[place];
        let Some(parent) = own.parent else {
            return Ok(match own.step {
                Step::Local(local) => self.home(local),
                Step::Static(def) => {
                    let pointer = self.known_pointer(Pointer::to(To::Static(def)));
                    Spot::at(Loc::Behind { pointer, at: 0 })
                }
                _ => unreachable!("only a local and a static stand alone"),
            });
        };
        let above = self.place(parent)?;
        let info = self.info(parent);
        let (elem, array) = match &info.form {
            Form::Array { elem, len } | Form::Vector { lane: elem, len } => (elem.size, Some(*len)),
            Form::Slice(elem) => (elem.size, None),
            Form::Str => (1, None),
            _ => (self.info(place).size, None),
        };
        let is_checked = self.checked.contains(&place);
        Ok(match own.step {
            Step::Field(index) | Step::Payload(index) => match &info.form {
                Form::Packed(bits) => {
                    let own = bits[index as usize];
                    let (from, size) = above.bits.map_or((0, info.size), |(above, size)| (above.from, size));
                    let bits = Bits { from: from + own.from, ..own };
                    Spot { bits: Some((bits, size)), ..above }
                }
                _ => above.plus(info.offset(index)),
            },
            Step::Deref => {
                let pointer = match above.loc {
                    Loc::Registers(pointer) => pointer,
                    _ => self.load(above, info)?,
                };
                let is_wide = Class::of(info) == Class::Triple;
                Spot {
                    meta: is_wide.then_some(pointer + 2),
                    ..Spot::at(Loc::Behind { pointer, at: 0 })
                }
            }
            Step::Index(index) => {
                let index = self.index(index);
                if !is_checked {
                    let len = self.len(above, array)?;
                    self.emit(Op::Within { index, len });
                }
                self.element(above, index, elem, 2)
            }
            Step::FromStart(index) => {
                let index = u64::from(index);
                match array {
                    Some(len) if index >= len => return Err(Undefined::Unchecked.into()),
                    None if !is_checked => {
                        let (index, len) = (self.number(index), self.len(above, None)?);
                        self.emit(Op::Within { index, len });
                    }
                    _ => {}
                }
                above.plus(index.saturating_mul(elem))
            }
            Step::FromEnd { back, .. } => match array {
                Some(len) => above.plus(len.saturating_sub(back.into()).saturating_mul(elem)),
                None => {
                    let index = self.before_end(above, back)?;
                    let len = self.len(above, None)?;
                    self.emit(Op::Within { index, len });
                    self.element(above, index, elem, 2)
                }
            },
            Step::Range { start, end } => {
                let (start, end) = (self.index(start), self.index(end));
                if !is_checked {
                    let len = self.len(above, array)?;
                    self.emit(Op::WithinRange { start, end, len });
                }
                self.range(above, (start, end), elem)
            }
            Step::Middle { front, back } => match array {
                Some(_) => above.plus(u64::from(front).saturating_mul(elem)),
                None => {
                    let (start, end) = (self.number(front.into()), self.before_end(above, back)?);
                    let len = self.len(above, None)?;
                    self.emit(Op::WithinRange { start, end, len });
                    self.range(above, (start, end), elem)
                }
            },
            Step::Local(_) | Step::Static(_) => unreachable!("a local has no parent"),
        })
    }

    /// The index that is `back` before the end of the slice. When there are fewer, it is
    /// more than the length.
    fn before_end(&mut self, slice: Spot, back: u32) -> Lowered<R> {
        let (len, back) = (self.len(slice, None)?, self.number(back.into()));
        let to = self.temp(1);
        self.emit(Op::WrapSub64(to, len, back));
        Ok(to)
    }

    /// The place `index` elements of `size` bytes after `first`. Its pointer is in the first
    /// two of `words` registers.
    fn element(&mut self, first: Spot, index: R, size: u64, words: usize) -> Spot {
        let to = self.temp(words);
        let (pointer, at) = self.pointer(first);
        match u8::try_from(size) {
            Ok(size) => self.emit(Op::Index { size, to, pointer, index }),
            Err(_) => {
                let (size, by) = (self.number(size), self.temp(1));
                self.emit(Op::WrapMul64(by, index, size));
                self.emit(Op::Index { size: 1, to, pointer, index: by });
            }
        }
        Spot::at(Loc::Behind { pointer: to, at })
    }

    fn range(&mut self, first: Spot, (start, end): (R, R), size: u64) -> Spot {
        let own = self.element(first, start, size, 3);
        let Loc::Behind { pointer, .. } = own.loc else { unreachable!("an element is behind a pointer") };
        self.emit(Op::WrapSub64(pointer + 2, end, start));
        Spot { meta: Some(pointer + 2), ..own }
    }

    /// The register of how many elements there are, in an array of the length `array` or in a
    /// slice.
    pub fn len(&mut self, spot: Spot, array: Option<u64>) -> Lowered<R> {
        match (array, spot.meta) {
            (Some(len), _) => Ok(self.number(len)),
            (None, Some(len)) => Ok(len),
            (None, None) => Err(Failure::Reported),
        }
    }

    /// A pointer, and how many bytes after it the spot is.
    fn pointer(&mut self, spot: Spot) -> (R, u64) {
        match spot.loc {
            Loc::Behind { pointer, at } => (pointer, at),
            Loc::Own { at, block: Some((index, start)) } => {
                let to = self.temp(2);
                self.emit(Op::Local { to, index });
                (to, at - start)
            }
            Loc::Nothing | Loc::Registers(_) | Loc::Next(_) | Loc::Own { block: None, .. } => {
                unreachable!("a local that a pointer is to has a block")
            }
        }
    }

    /// A pointer that is so many bytes before the spot that an instruction can say it.
    fn pointer_near(&mut self, pointer: R, at: u64) -> (R, u16) {
        match u16::try_from(at) {
            Ok(at) => (pointer, at),
            Err(_) => {
                let (to, index) = (self.temp(2), self.number(at));
                self.emit(Op::Index { size: 1, to, pointer, index });
                (to, 0)
            }
        }
    }

    /// A pointer to the spot, with what it has beside it.
    pub fn address(&mut self, spot: Spot) -> R {
        let (pointer, at) = self.pointer(spot);
        if (at == 0) && spot.meta.is_none_or(|meta| meta == (pointer + 2)) {
            return pointer;
        }
        let to = self.temp(if spot.meta.is_some() { 3 } else { 2 });
        let (pointer, by) = self.pointer_near(pointer, at);
        self.emit(Op::Add { to, pointer, by });
        if let Some(meta) = spot.meta {
            self.emit(Op::Move(to + 2, meta));
        }
        to
    }

    pub fn side(&mut self, spot: Spot) -> Side {
        match spot.loc {
            Loc::Own { at, .. } => Side::Own(near(at)),
            Loc::Next(at) => Side::Next(near(at)),
            Loc::Behind { pointer, at } => match u32::try_from(at) {
                Ok(at) => Side::At { pointer, at },
                Err(_) => {
                    let (pointer, at) = self.pointer_near(pointer, at);
                    Side::At { pointer, at: at.into() }
                }
            },
            Loc::Nothing | Loc::Registers(_) => unreachable!("it is in memory"),
        }
    }

    pub fn memory(&mut self, spot: Spot, info: &Rc<Info>) -> u32 {
        let at = self.side(spot);
        self.out.memory.push(Memory { at, info: info.clone() });
        self.out.memory.len() as u32 - 1
    }

    // ---------------------------------------------------------------------
    // Reads and writes

    /// The number at the spot. One that is not of all its bytes is as it is stored.
    pub fn load_number(&mut self, spot: Spot, kind: Kind) -> R {
        let is_signed = kind.is_signed() && kind.is_any();
        let to = self.temp(1);
        let op = match spot.loc {
            Loc::Own { at, .. } => {
                let at = near(at);
                match (kind.size(), is_signed) {
                    (1, false) => Op::LoadOwn1 { to, at },
                    (2, false) => Op::LoadOwn2 { to, at },
                    (4, false) => Op::LoadOwn4 { to, at },
                    (1, true) => Op::LoadOwn1S { to, at },
                    (2, true) => Op::LoadOwn2S { to, at },
                    (4, true) => Op::LoadOwn4S { to, at },
                    _ => Op::LoadOwn8 { to, at },
                }
            }
            Loc::Behind { pointer, at } => {
                let (pointer, at) = self.pointer_near(pointer, at);
                match (kind.size(), is_signed) {
                    (1, false) => Op::Load1 { to, pointer, at },
                    (2, false) => Op::Load2 { to, pointer, at },
                    (4, false) => Op::Load4 { to, pointer, at },
                    (1, true) => Op::Load1S { to, pointer, at },
                    (2, true) => Op::Load2S { to, pointer, at },
                    (4, true) => Op::Load4S { to, pointer, at },
                    _ => Op::Load8 { to, pointer, at },
                }
            }
            Loc::Registers(register) => Op::Move(to, register),
            Loc::Nothing | Loc::Next(_) => unreachable!("a number is in memory of its own"),
        };
        self.emit(op);
        to
    }

    /// The value at the spot, which registers can hold.
    pub fn load(&mut self, spot: Spot, info: &Rc<Info>) -> Lowered<R> {
        if let Loc::Registers(register) = spot.loc {
            return Ok(register);
        }
        if let Some((bits, size)) = spot.bits {
            let whole = self.load_number(Spot { bits: None, ..spot }, Kind::bytes(size));
            let kind = Kind::of(info).unwrap_or(Kind::U64);
            let to = self.temp(1);
            let width = Kind::int(kind.is_signed(), bits.width);
            self.emit(Op::GetBits { from: bits.from as u8, to, whole, width });
            return Ok(if kind == Kind::CHAR { self.check(to, kind, info) } else { to });
        }
        Ok(match Class::of(info) {
            Class::Number(kind) => {
                let to = self.load_number(spot, kind);
                let to = if kind.is_any() { to } else { self.check(to, kind, info) };
                // What a pointer is to may have been written as another type.
                if let (TyKind::Pattern { .. }, Loc::Behind { .. }) = (self.db.types.kind(info.ty), spot.loc) {
                    self.emit_typed(Op::CheckIn { value: to }, info.ty);
                }
                to
            }
            class @ (Class::Pair | Class::Triple) => {
                let to = self.temp(class.words());
                if let Form::Fn | Form::Object { .. } = info.form {
                    let index = self.memory(spot, info);
                    self.emit(Op::LoadAny { to, index });
                    return Ok(to);
                }
                let is_wide = class == Class::Triple;
                let op = match spot.loc {
                    Loc::Behind { pointer, at } => {
                        let (pointer, at) = self.pointer_near(pointer, at);
                        match is_wide {
                            true => Op::LoadTriple { to, pointer, at },
                            false => Op::LoadPair { to, pointer, at },
                        }
                    }
                    Loc::Own { at, .. } if is_wide => Op::LoadOwnTriple { to, at: near(at) },
                    Loc::Own { at, .. } => Op::LoadOwnPair { to, at: near(at) },
                    Loc::Nothing | Loc::Registers(_) | Loc::Next(_) => unreachable!("it is in memory"),
                };
                self.emit_typed(op, info.ty);
                to
            }
            Class::Nothing | Class::Memory(_) => return Err(Failure::Reported),
        })
    }

    fn check(&mut self, value: R, kind: Kind, info: &Info) -> R {
        let to = self.temp(1);
        self.emit_typed(Op::Check { kind, to, value }, info.ty);
        to
    }

    pub fn store_number(&mut self, spot: Spot, size: u64, value: R) {
        let op = match spot.loc {
            Loc::Own { at, .. } => {
                let at = near(at);
                match size {
                    1 => Op::StoreOwn1 { value, at },
                    2 => Op::StoreOwn2 { value, at },
                    4 => Op::StoreOwn4 { value, at },
                    _ => Op::StoreOwn8 { value, at },
                }
            }
            Loc::Behind { pointer, at } => {
                let (pointer, at) = self.pointer_near(pointer, at);
                match size {
                    1 => Op::Store1 { value, pointer, at },
                    2 => Op::Store2 { value, pointer, at },
                    4 => Op::Store4 { value, pointer, at },
                    _ => Op::Store8 { value, pointer, at },
                }
            }
            Loc::Registers(to) => return self.move_to(to, value, 1),
            Loc::Nothing => return,
            Loc::Next(_) => unreachable!("only what is in memory goes there"),
        };
        self.emit(op);
    }

    /// Writes a value of the type `info`.
    pub fn store(&mut self, to: Spot, info: &Rc<Info>, got: Got) -> Lowered<()> {
        if info.size == 0 {
            return Ok(());
        }
        if let Some((bits, size)) = to.bits {
            let value = self.number_in(got, info)?;
            let spot = Spot { bits: None, ..to };
            let whole = self.load_number(spot, Kind::bytes(size));
            let width = Kind::int(false, bits.width);
            self.emit(Op::SetBits { from: bits.from as u8, whole, value, width });
            self.store_number(spot, size, whole);
            return Ok(());
        }
        let value = match got {
            Got::Nothing => return Err(Failure::Reported),
            Got::Memory(from, moved) => {
                self.copy(to, from, info, moved);
                return Ok(());
            }
            Got::Words(value) => value,
        };
        let class = Class::of(info);
        if let Loc::Registers(first) = to.loc {
            self.move_to(first, value, class.words());
            return Ok(());
        }
        match class {
            Class::Pair => {
                let op = match to.loc {
                    Loc::Behind { pointer, at } => {
                        let (pointer, at) = self.pointer_near(pointer, at);
                        Op::StorePair { value, pointer, at }
                    }
                    Loc::Own { at, .. } => Op::StoreOwnPair { value, at: near(at) },
                    _ => unreachable!("a pointer is stored in memory"),
                };
                self.emit(op);
            }
            Class::Triple if matches!(info.form, Form::Object { .. }) => {
                let index = self.memory(to, info);
                self.emit(Op::StoreAny { value, index });
            }
            Class::Triple => {
                let op = match to.loc {
                    Loc::Behind { pointer, at } => {
                        let (pointer, at) = self.pointer_near(pointer, at);
                        Op::StoreTriple { value, pointer, at }
                    }
                    Loc::Own { at, .. } => Op::StoreOwnTriple { value, at: near(at) },
                    _ => unreachable!("a pointer is stored in memory"),
                };
                self.emit(op);
            }
            // That of a union without payloads is a number too.
            Class::Number(_) | Class::Memory(1 | 2 | 4 | 8) => self.store_number(to, info.size, value),
            Class::Nothing | Class::Memory(_) => return Err(Failure::Reported),
        }
        Ok(())
    }

    pub fn copy(&mut self, to: Spot, from: Spot, info: &Info, moved: bool) {
        let (to, from) = (self.side(to), self.side(from));
        self.out.copies.push(Copying {
            to,
            from,
            size: info.size,
            align: info.align,
            moved,
        });
        self.emit(Op::Copy(self.out.copies.len() as u32 - 1));
    }

    pub fn clear(&mut self, spot: Spot, info: &Rc<Info>) {
        if info.size > 0 {
            let index = self.memory(spot, info);
            self.emit(Op::Clear(index));
        }
    }

    /// The register of a value of at most eight bytes. One that is no number has it as it is
    /// stored.
    pub fn number_in(&mut self, got: Got, info: &Info) -> Lowered<R> {
        match got {
            Got::Nothing => Ok(self.number(0)),
            Got::Words(value) => Ok(value),
            Got::Memory(spot, _) => match info.size {
                1 | 2 | 4 | 8 => Ok(self.load_number(spot, Kind::bytes(info.size))),
                _ => Err(Failure::Reported),
            },
        }
    }

    /// The number that a value is, with what kind of number: that of a union is its tag.
    pub fn number_of(&mut self, got: Got, info: &Info) -> Lowered<(R, Kind)> {
        let value = self.number_in(got, info)?;
        if let Form::Union(tags) = &info.form {
            let (kind, to) = (tag_kind(tags), self.temp(1));
            self.emit(Op::Widen { kind, to, value });
            return Ok((to, kind));
        }
        let kind = Kind::of(info).ok_or_else(|| self.not_yet(info))?;
        Ok((value, kind))
    }

    pub fn not_yet(&self, info: &Info) -> Failure {
        Why::NotYet(self.db.show(info.ty)).into()
    }

    // ---------------------------------------------------------------------
    // Operands

    pub fn operand(&mut self, operand: Operand) -> Lowered<(Got, Rc<Info>)> {
        let (place, moved) = match operand {
            Operand::Copy(place) => (place, false),
            Operand::Move(place) => (place, true),
            Operand::Const(slot) => return self.constant(slot),
        };
        let info = self.info(place);
        if info.size == 0 {
            return Ok((Got::Nothing, info.clone()));
        }
        let spot = self.place(place)?;
        let moved = moved && self.is_seen(place);
        if (Class::of(info).words() == 0) && spot.bits.is_none() {
            return Ok((Got::Memory(spot, moved), info.clone()));
        }
        let value = self.load(spot, info)?;
        if moved && spot.bits.is_none() {
            self.clear(spot, info);
        }
        Ok((Got::Words(value), info.clone()))
    }

    fn constant(&mut self, slot: ConstSlot) -> Lowered<(Got, Rc<Info>)> {
        let own = self.instance.tables[slot];
        let info = info::info(self.db, own.ty).map_err(failure)?;
        let got = match own.kind {
            ConstKind::Void => Got::Nothing,
            ConstKind::Int(value) => {
                let kind = Kind::of(&info).unwrap_or(Kind::U64);
                Got::Words(self.number(kind.widen(value as u64)))
            }
            ConstKind::Float(bits) => Got::Words(self.number(match info.size {
                4 => (f64::from_bits(bits) as f32).to_bits().into(),
                _ => bits,
            })),
            ConstKind::Str(text) => {
                let id = self.db.text_data(text, false);
                let len = self.db.data(id).bytes().len() as u64;
                // An empty one has no bytes to point at, and is not 0.
                let to = self.known_pointer(Pointer::to(To::Data(id)));
                self.number(len);
                Got::Words(to)
            }
            ConstKind::CStr(text) => {
                let id = self.db.text_data(text, true);
                Got::Words(self.known_pointer(Pointer::to(To::Data(id))))
            }
            ConstKind::Item { of, by_ref } => {
                let Target::Code(code) = instance::resolve(self.db, of) else { return Err(Failure::Reported) };
                self.computed(code, by_ref, &info)?
            }
            ConstKind::Computed { index, by_ref } => {
                let of = self.db.function_of(self.instance.code);
                let of = of.expect("the compiler writes no `comptime`");
                self.computed(Code::Computed { of, index }, by_ref, &info)?
            }
            ConstKind::TypeId(ty) => {
                let id = self.db.type_id(ty);
                Got::Words(self.number(id))
            }
            ConstKind::Type(ty) => Got::Words(self.number(ty.to_bits())),
            ConstKind::Fn(_) if info.size == 0 => Got::Nothing,
            ConstKind::Fn(of) => {
                let pointer = match instance::resolve(self.db, of) {
                    Target::Code(code) => self.db.pointer_to_code(code),
                    Target::Foreign(def) => Pointer::to(To::Foreign(def)),
                    _ => return Err(Why::NotYet(self.db.path(of.def)).into()),
                };
                Got::Words(self.known_pointer(pointer))
            }
            ConstKind::Closure(ty) => {
                let pointer = self.db.pointer_to_code(Code::Glue(Glue::Function(ty)));
                Got::Words(self.known_pointer(pointer))
            }
            ConstKind::Value(value) => return Err(Why::NotYet(self.db.show_value(value)).into()),
            ConstKind::TypeInfo { .. } | ConstKind::Offset { .. } | ConstKind::Satisfies { .. } => {
                unreachable!("an instance has the answer")
            }
        };
        Ok((got, info))
    }

    /// The value that `code` gives, or a reference to it.
    fn computed(&mut self, code: Code, by_ref: bool, info: &Rc<Info>) -> Lowered<Got> {
        self.out.computed.push(Computed { code, known: Default::default() });
        let (to, index) = (self.temp(2), self.out.computed.len() as u32 - 1);
        self.emit(Op::Computed { to, index });
        let spot = Spot::at(Loc::Behind { pointer: to, at: 0 });
        Ok(match Class::of(info) {
            _ if by_ref => Got::Words(to),
            Class::Nothing => Got::Nothing,
            Class::Memory(_) => Got::Memory(spot, false),
            _ => Got::Words(self.load(spot, info)?),
        })
    }
}
