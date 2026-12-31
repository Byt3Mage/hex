//! What a `Set` writes: values made of parts, and what operators give.

use std::rc::Rc;

use hex_syntax::index::Idx;

use super::{Got, Lower, Lowered, Spot, failure, tag_kind};
use crate::{
    eval::{
        Why,
        code::{Class, Failure, Kind, Memory, Op, R, Repeating, Side},
        info::{self, Bits, Form, Info, Tags},
    },
    mir::{BinOp, Compare, Convert, Mode, Operand, PlaceId, UnOp, Value, instance::Intrinsic, lanes::Lanes},
    types::{layout::Tag, ty::TyKind},
};

impl Lower<'_> {
    // ---------------------------------------------------------------------
    // What a `Set` writes

    pub fn set(&mut self, to: PlaceId, value: Value) -> Lowered<()> {
        let info = self.info(to);
        let instance = self.instance;
        let got = match value {
            Value::Build(parts) => return self.made(to, info, value, &instance.body()[parts]),
            Value::Variant { payload, .. } => return self.made(to, info, value, &[payload]),
            Value::Repeat { value: own, .. } => return self.made(to, info, value, &[own]),
            Value::Binary(BinOp::Concat, lhs, rhs) => return self.made(to, info, value, &[lhs, rhs]),
            Value::Use(operand) => self.operand(operand)?.0,
            Value::Borrow { place, .. } => {
                let spot = self.place(place)?;
                let to = self.address(spot);
                // What a local is needs no check.
                if self.roots[place.index()].is_none() {
                    self.check_borrow(to, self.info(place), spot.meta.is_some());
                }
                Got::Words(to)
            }
            Value::Address { place, .. } => {
                let spot = self.place(place)?;
                Got::Words(self.address(spot))
            }
            Value::Tag(place) => Got::Words(self.tag(place, info)?),
            Value::Len(place) => {
                let spot = self.place(place)?;
                let array = match self.info(place).form {
                    Form::Array { len, .. } => Some(len),
                    _ => None,
                };
                Got::Words(self.len(spot, array)?)
            }
            Value::TypeOf(place) => {
                let ty = self.place(place)?.meta.ok_or(Failure::Reported)?;
                let to = self.temp(1);
                self.emit(Op::TypeIdOf(to, ty));
                Got::Words(to)
            }
            Value::Unary(op, operand) if self.is_vector(operand) => {
                return self.rare(Intrinsic::Lanes(Lanes::Unary(op)), None, &[operand], to);
            }
            Value::Binary(op, lhs, rhs) if self.is_vector(lhs) => {
                return self.rare(Intrinsic::Lanes(Lanes::Binary(op)), None, &[lhs, rhs], to);
            }
            Value::Convert(_, operand) if self.is_vector(operand) => {
                return self.rare(Intrinsic::Lanes(Lanes::Convert), None, &[operand], to);
            }
            Value::Unary(op, operand) => {
                let (got, own) = self.operand(operand)?;
                Got::Words(self.unary(op, got, &own)?)
            }
            Value::Binary(op, lhs, rhs) => {
                let (lhs, own) = self.operand(lhs)?;
                let (rhs, other) = self.operand(rhs)?;
                Got::Words(self.binary(op, (lhs, &own), (rhs, &other))?)
            }
            Value::Convert(how, operand) => {
                let (got, own) = self.operand(operand)?;
                self.convert(how, got, &own, info)?
            }
        };
        if info.size == 0 {
            return Ok(());
        }
        let to = self.place(to)?;
        self.store(to, info, got)
    }

    fn is_vector(&mut self, operand: Operand) -> bool {
        self.type_of(operand)
            .is_ok_and(|info| matches!(info.form, Form::Vector { .. }))
    }

    /// Whether writing the place may change what one of the operands reads.
    fn may_overlap(&self, to: PlaceId, operands: &[Operand]) -> bool {
        let mut places = operands.iter().filter_map(|operand| operand.place());
        places.any(|place| {
            if self.info(place).size == 0 {
                return false;
            }
            match (self.roots[to.index()], self.roots[place.index()]) {
                (Some(to), Some(own)) => to == own,
                (Some(_), None) => self.is_seen(to),
                (None, Some(_)) => self.is_seen(place),
                (None, None) => true,
            }
        })
    }

    /// Makes `value` of its parts in `to`, or first beside it, when it is made of what is
    /// there.
    fn made(&mut self, to: PlaceId, info: &Rc<Info>, value: Value, operands: &[Operand]) -> Lowered<()> {
        if info.size == 0 {
            for &operand in operands {
                self.operand(operand)?;
            }
            return Ok(());
        }
        let spot = self.place(to)?;
        if spot.bits.is_none() && !self.may_overlap(to, operands) {
            return self.make(spot, info, value);
        }
        let beside = self.beside(info.size);
        self.make(beside, info, value)?;
        self.store(spot, info, Got::Memory(beside, false))
    }

    fn make(&mut self, to: Spot, info: &Rc<Info>, value: Value) -> Lowered<()> {
        // What one part needs on the way, the next can use again.
        let (next, free) = (self.next, self.free);
        match value {
            Value::Build(parts) => {
                let instance = self.instance;
                let parts = &instance.body()[parts];
                if let Form::Packed(bits) = &info.form {
                    let whole = self.number(0);
                    let next = self.next;
                    for (&part, bits) in parts.iter().zip(bits) {
                        let (got, own) = self.operand(part)?;
                        let value = self.number_in(got, &own)?;
                        let width = Kind::int(false, bits.width);
                        self.emit(Op::SetBits { from: bits.from as u8, whole, value, width });
                        self.next = next;
                    }
                    self.store_number(to, info.size, whole);
                    return Ok(());
                }
                self.clear(to, info);
                for (index, &part) in parts.iter().enumerate() {
                    let (got, own) = self.operand(part)?;
                    let offset = match info.form {
                        Form::Array { .. } | Form::Vector { .. } => (index as u64) * own.size,
                        Form::Struct => info.offset(index as u32),
                        _ => return Err(self.not_yet(info)),
                    };
                    self.store(to.plus(offset), &own, got)?;
                    (self.next, self.free) = (next, free);
                }
            }
            Value::Variant { index, payload } => {
                let (got, own) = self.operand(payload)?;
                self.make_variant(to, info, index, got, &own)?;
            }
            Value::Repeat { value, .. } => {
                let (got, own) = self.operand(value)?;
                self.store(to, &own, got)?;
                if own.size < info.size {
                    let at = self.side(to);
                    self.out.repeats.push(Repeating { at, elem: own.size, size: info.size });
                    self.emit(Op::Repeat(self.out.repeats.len() as u32 - 1));
                }
            }
            Value::Binary(_, lhs, rhs) => {
                let (got, own) = self.operand(lhs)?;
                self.store(to, &own, got)?;
                let second = to.plus(own.size);
                let (got, own) = self.operand(rhs)?;
                self.store(second, &own, got)?;
            }
            _ => unreachable!("nothing else has parts"),
        }
        Ok(())
    }

    /// Writes the variant `index` with its payload.
    fn make_variant(&mut self, to: Spot, info: &Rc<Info>, index: u32, payload: Got, own: &Rc<Info>) -> Lowered<()> {
        let index_of = self.memory(to, info);
        if let Form::Raw = info.form {
            // Every other byte is set to zero (spec 10.17.8).
            self.emit(Op::Zero(index_of));
            return self.store(to, own, payload);
        }
        self.emit(Op::Clear(index_of));
        match info.layout.as_ref().and_then(|layout| layout.tag.as_ref()) {
            Some(Tag::Stored { bytes, values }) => {
                if *bytes > 0 {
                    let tag = self.number(values[index as usize]);
                    self.store_number(to, *bytes, tag);
                }
                self.store(to.plus(info.offset(index)), own, payload)
            }
            Some(&Tag::Unused { offset, bytes, none }) => {
                match matches!(info.form, Form::Union(Tags { none, .. }) if none == index) {
                    true => {
                        let tag = self.number(none);
                        self.store_number(to.plus(offset), bytes, tag);
                        Ok(())
                    }
                    false => self.store(to, own, payload),
                }
            }
            None => Err(Failure::Reported),
        }
    }

    /// The tag of the union in the place, as an integer of the type `to`.
    fn tag(&mut self, place: PlaceId, to: &Info) -> Lowered<R> {
        let info = self.info(place);
        let spot = self.place(place)?;
        let Form::Union(tags) = &info.form else { return Err(Failure::Reported) };
        let kind = Kind::of(to).unwrap_or(Kind::U64);
        let stored = info.layout.as_ref().and_then(|layout| layout.tag.as_ref());
        let tag = match stored {
            _ if spot.bits.is_some() => {
                let (bits, size) = spot.bits.unwrap_or((Bits { from: 0, width: 64 }, 8));
                let whole = self.load_number(Spot { bits: None, ..spot }, Kind::bytes(size));
                let tag = self.temp(1);
                let width = Kind::int(false, bits.width);
                self.emit(Op::GetBits { from: bits.from as u8, to: tag, whole, width });
                tag
            }
            Some(Tag::Stored { bytes: 0, .. }) => self.number(0),
            Some(&Tag::Stored { bytes, .. }) => {
                let tag = self.load_number(spot, Kind::bytes(bytes));
                let is_row = tags
                    .values
                    .iter()
                    .enumerate()
                    .all(|(index, &value)| value == (index as u64));
                match (tags.is_open, is_row) {
                    (true, _) => {}
                    (false, true) => {
                        let count = tags.values.len() as u32;
                        self.emit_typed(Op::Variant { tag, count }, info.ty);
                    }
                    (false, false) => {
                        let index = self.memory(spot, info);
                        self.emit(Op::VariantAny { tag, index });
                    }
                }
                tag
            }
            _ => {
                let (index, tag) = (self.memory(spot, info), self.temp(1));
                self.emit(Op::TagAny { to: tag, index });
                tag
            }
        };
        if kind.is_signed() {
            let to = self.temp(1);
            self.emit(Op::Widen { kind, to, value: tag });
            return Ok(to);
        }
        Ok(tag)
    }

    /// A reference must point at memory that it can be used for (spec 10.21.10).
    fn check_borrow(&mut self, pointer: R, info: &Rc<Info>, is_wide: bool) {
        let (elem, align, is_slice) = match &info.form {
            Form::Slice(elem) => (elem.size, elem.align, true),
            Form::Str => (1, 1, true),
            _ => (info.size, info.align, false),
        };
        let align = align.trailing_zeros() as u8;
        match u32::try_from(elem) {
            Ok(size) if is_slice => self.emit(Op::CheckSlice { align, pointer, size }),
            Ok(size) if !is_wide => self.emit(Op::CheckRef { align, pointer, size }),
            _ => {
                self.out.memory.push(Memory { at: Side::Own(0), info: info.clone() });
                let index = self.out.memory.len() as u32 - 1;
                self.emit(Op::CheckAny { pointer, index });
            }
        }
    }

    // ---------------------------------------------------------------------
    // Operators

    pub fn unary(&mut self, op: UnOp, got: Got, info: &Info) -> Lowered<R> {
        let value = self.number_in(got, info)?;
        let kind = Kind::of(info).filter(|&kind| match op {
            UnOp::Neg(_) => kind.is_float() || kind.is_int(),
            UnOp::Not => (kind == Kind::BOOL) || kind.is_int(),
        });
        let kind = kind.ok_or_else(|| self.not_yet(info))?;
        let to = self.temp(1);
        self.emit(Op::Move(to, value));
        self.emit(Op::Unary { op, kind, to });
        Ok(to)
    }

    pub fn binary(&mut self, op: BinOp, (lhs, info): (Got, &Info), (rhs, other): (Got, &Info)) -> Lowered<R> {
        if let (BinOp::Compare(how), class @ (Class::Pair | Class::Triple)) = (op, Class::of(info)) {
            let (Got::Words(a), Got::Words(b)) = (lhs, rhs) else { return Err(Failure::Reported) };
            let to = self.temp(1);
            self.emit(match class {
                Class::Pair => Op::ComparePointers { how, to, a, b },
                _ => Op::CompareWide { how, to, a, b },
            });
            return Ok(to);
        }
        let (mut a, mut b) = (self.number_in(lhs, info)?, self.number_in(rhs, other)?);
        if let TyKind::Type(_) = self.db.types.kind(info.ty) {
            for ty in [&mut a, &mut b] {
                let to = self.temp(1);
                self.emit(Op::Erased(to, *ty));
                *ty = to;
            }
        }
        let kind = match (Kind::of(info), op) {
            (Some(kind), _) if kind != Kind::CHAR => kind,
            (_, BinOp::Compare(_)) => Kind::U64,
            _ => return Err(self.not_yet(info)),
        };
        let to = self.temp(1);
        if let Some(op) = fast(op, kind, to, a, b) {
            self.emit(op);
            return Ok(to);
        }
        self.emit(Op::Move(to, a));
        self.emit(Op::Math { op, kind, to, by: b });
        Ok(to)
    }

    fn convert(&mut self, how: Convert, got: Got, from: &Rc<Info>, to: &Rc<Info>) -> Lowered<Got> {
        let pointer = |got: Got| match got {
            Got::Words(pointer) => Ok(pointer),
            _ => Err(Failure::Reported),
        };
        Ok(match how {
            Convert::Number => Got::Words(self.convert_number(got, from, to)?),
            Convert::Pointer | Convert::Upcast => got,
            Convert::Expose => return Err(Why::Address.into()),
            Convert::Slice => {
                let (from, &Form::Thin(array)) = (pointer(got)?, &from.form) else { return Err(Failure::Reported) };
                let array = info::info(self.db, array).map_err(failure)?;
                let Form::Array { len, .. } = array.form else { return Err(Failure::Reported) };
                let to = self.temp(3);
                self.emit(Op::Move2(to, from));
                self.set_number(to + 2, len);
                Got::Words(to)
            }
            Convert::Object => {
                let (from, &Form::Thin(ty)) = (pointer(got)?, &from.form) else { return Err(Failure::Reported) };
                let to = self.temp(3);
                self.emit(Op::Move2(to, from));
                self.set_number(to + 2, ty.to_bits());
                Got::Words(to)
            }
        })
    }

    pub fn convert_number(&mut self, got: Got, from: &Info, to: &Info) -> Lowered<R> {
        // A union is made from the number of its tag.
        let kind = match &to.form {
            Form::Union(tags) => tag_kind(tags),
            _ => match Kind::of(to) {
                Some(kind) if kind != Kind::BOOL => kind,
                _ => return Err(self.not_yet(to)),
            },
        };
        let (value, own) = self.number_of(got, from)?;
        let is_wider = (own.is_signed() == kind.is_signed()) && (kind.bits() >= own.bits());
        let fits = is_wider || (!own.is_signed() && (kind.bits() > own.bits()));
        let op = |to: R| match own.is_float() || kind.is_float() {
            true => Op::Convert { from: own, kind, to, value },
            false => Op::Widen { kind, to, value },
        };
        if (own == kind) || (fits && !own.is_float() && !kind.is_float()) {
            return Ok(value);
        }
        let to = self.temp(1);
        self.emit(op(to));
        Ok(to)
    }
}

/// The one instruction that does `op`, when there is one.
fn fast(op: BinOp, kind: Kind, to: R, a: R, b: R) -> Option<Op> {
    const I32: Kind = Kind::int(true, 32);
    const U32: Kind = Kind::int(false, 32);
    const I64: Kind = Kind::int(true, 64);
    if kind.is_float() {
        return None;
    }
    let is_signed = kind.is_signed();
    Some(match (op, kind) {
        (BinOp::Add(Mode::Checked), I32) => Op::AddI32(to, a, b),
        (BinOp::Sub(Mode::Checked), I32) => Op::SubI32(to, a, b),
        (BinOp::Mul(Mode::Checked), I32) => Op::MulI32(to, a, b),
        (BinOp::Add(Mode::Checked), U32) => Op::AddU32(to, a, b),
        (BinOp::Sub(Mode::Checked), U32) => Op::SubU32(to, a, b),
        (BinOp::Mul(Mode::Checked), U32) => Op::MulU32(to, a, b),
        (BinOp::Add(Mode::Checked), I64) => Op::AddI64(to, a, b),
        (BinOp::Sub(Mode::Checked), I64) => Op::SubI64(to, a, b),
        (BinOp::Mul(Mode::Checked), I64) => Op::MulI64(to, a, b),
        (BinOp::Add(Mode::Checked), Kind::U64) => Op::AddU64(to, a, b),
        (BinOp::Sub(Mode::Checked), Kind::U64) => Op::SubU64(to, a, b),
        (BinOp::Mul(Mode::Checked), Kind::U64) => Op::MulU64(to, a, b),
        (BinOp::Add(Mode::Wrapping), U32) => Op::WrapAdd32(to, a, b),
        (BinOp::Sub(Mode::Wrapping), U32) => Op::WrapSub32(to, a, b),
        (BinOp::Mul(Mode::Wrapping), U32) => Op::WrapMul32(to, a, b),
        (BinOp::Add(Mode::Wrapping), I64 | Kind::U64) => Op::WrapAdd64(to, a, b),
        (BinOp::Sub(Mode::Wrapping), I64 | Kind::U64) => Op::WrapSub64(to, a, b),
        (BinOp::Mul(Mode::Wrapping), I64 | Kind::U64) => Op::WrapMul64(to, a, b),
        (BinOp::BitAnd, _) => Op::And(to, a, b),
        (BinOp::BitOr, _) => Op::Or(to, a, b),
        (BinOp::BitXor, _) => Op::Xor(to, a, b),
        (BinOp::Compare(how), _) => match (how, is_signed) {
            (Compare::Eq, _) => Op::Equal(to, a, b),
            (Compare::Ne, _) => Op::NotEqual(to, a, b),
            (Compare::Lt, true) => Op::LessS(to, a, b),
            (Compare::Lt, false) => Op::LessU(to, a, b),
            (Compare::Le, true) => Op::LessEqualS(to, a, b),
            (Compare::Le, false) => Op::LessEqualU(to, a, b),
            (Compare::Gt, true) => Op::LessS(to, b, a),
            (Compare::Gt, false) => Op::LessU(to, b, a),
            (Compare::Ge, true) => Op::LessEqualS(to, b, a),
            (Compare::Ge, false) => Op::LessEqualU(to, b, a),
        },
        _ => return None,
    })
}
