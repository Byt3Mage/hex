//! What `core` does through a builtin without a body.

use super::{
    Base, Block, Pointer, Run, Stop, Undefined, Why,
    info::{Form, Info, Tags},
    memory::WORD,
    ops::{Float, each_float},
    run::{HeapBlock, HeapState, Here, Machine},
    values::{Given, Meta, cut, unreadable, widen},
};
use crate::{
    bodies::tree::FnRef,
    mir::{BinOp, Compare, Convert, Mode, Operand, PlaceId, UnOp, instance::Intrinsic},
    types::ty::{Arg, TyId},
};

impl Machine<'_> {
    pub fn intrinsic(
        &mut self,
        here: &Here,
        intrinsic: Intrinsic,
        of: FnRef,
        args: &[Operand],
        to: PlaceId,
    ) -> Run<()> {
        let result = here.info(to);
        let mut given = [Given::Nothing; 5];
        let mut infos: Vec<&Info> = Vec::with_capacity(args.len());
        for (index, &arg) in args.iter().enumerate() {
            let (value, info) = self.operand(here, arg)?;
            given[index] = value;
            infos.push(info);
        }
        let [a, b, c, d, _] = given;
        let own = |index: usize| -> &Info { infos[index] };
        let done = match intrinsic {
            Intrinsic::SizeOf => word(self.ty_arg(of)?.size),
            Intrinsic::AlignOf => word(self.ty_arg(of)?.align),
            Intrinsic::TypeName => {
                let ty = self.named_ty(of)?;
                let name = self.db.show(ty);
                let name = self.db.interner.intern(&name);
                let id = self.db.text_data(name, false);
                let len = self.db.data(id).block.bytes.len() as u64;
                Given::Two(Pointer::to(Base::Data(id)), Meta::Len(len))
            }
            Intrinsic::TypeId => {
                let ty = self.named_ty(of)?;
                word(self.db.type_id(ty))
            }

            Intrinsic::IntType
            | Intrinsic::StructType
            | Intrinsic::UnionType
            | Intrinsic::TupleType
            | Intrinsic::OptionalOf
            | Intrinsic::ResultOf
            | Intrinsic::OwnOf
            | Intrinsic::RawOf
            | Intrinsic::RawMutOf
            | Intrinsic::ArrayOf => {
                let second = infos.get(1).copied().unwrap_or(own(0));
                word(self.made_type(intrinsic, [(a, own(0)), (b, second)])?.to_bits())
            }

            // What is moved into the call is gone.
            Intrinsic::Leak | Intrinsic::Prefetch => Given::Nothing,
            Intrinsic::Expect => a,
            Intrinsic::Unreachable => return Err(Undefined::Unreachable.into()),
            Intrinsic::Assume => match self.number_in(a, own(0))? {
                0 => return Err(Undefined::Assumed.into()),
                _ => Given::Nothing,
            },
            Intrinsic::Bitcast => {
                if own(0).size != result.size {
                    return Err(Undefined::Unchecked.into());
                }
                // It may be aligned otherwise.
                let slot = self.new_slot(own(0))?;
                let from = self.slot_pointer(slot);
                self.store(from, own(0), a)?;
                let beside = self.new_slot(result)?;
                let target = self.slot_pointer(beside);
                self.copy(from, target, result.size, 1)?;
                let value = self.load(target, result)?;
                let to = self.place(here, to)?;
                self.store_in(to, result, value)?;
                self.free_slots(slot);
                return Ok(());
            }
            Intrinsic::Same => word(
                match (a, b) {
                    (Given::Two(a, Meta::Len(m)), Given::Two(b, Meta::Len(n))) => (a == b) && (m == n),
                    _ => pointer(a)? == pointer(b)?,
                }
                .into(),
            ),
            Intrinsic::NoteText => {
                let text = self.text(a)?;
                self.note.push_str(&text);
                Given::Nothing
            }
            Intrinsic::NoteEnd => {
                let text = std::mem::take(&mut self.note);
                if let Some((file, span, _)) = self.at() {
                    self.db.note(file, span, text);
                }
                Given::Nothing
            }
            Intrinsic::TargetArch => word(self.db.target.arch as u64),
            Intrinsic::TargetOs => word(self.db.target.os as u64),

            Intrinsic::QuoteScope
            | Intrinsic::QuoteText
            | Intrinsic::QuotePut
            | Intrinsic::NewTokens
            | Intrinsic::LiteralTokens
            | Intrinsic::JoinTokens
            | Intrinsic::HasTokens
            | Intrinsic::NextToken
            | Intrinsic::TokenText
            | Intrinsic::TokensPart
            | Intrinsic::ReadTokens
            | Intrinsic::GivenItem
            | Intrinsic::NameTokens
            | Intrinsic::DocTokens
            | Intrinsic::TextTokens
            | Intrinsic::ShownTokens
            | Intrinsic::FailAt
            | Intrinsic::FailInText
            | Intrinsic::FailAtCall => self.macro_intrinsic(here, intrinsic, given, &infos)?,

            Intrinsic::Panic => return Err(Why::Panic(self.text(a)?).into()),
            Intrinsic::OutOfBounds => return Err(Why::Bounds.into()),
            Intrinsic::CharBoundary => return Err(Why::CharBoundary.into()),
            Intrinsic::OutOfMemory => return Err(Why::OutOfMemory.into()),
            Intrinsic::Overflow => return Err(Why::Overflow.into()),

            Intrinsic::Len => match a {
                Given::Two(_, Meta::Len(len)) => word(len),
                _ => return Err(Stop::Failed),
            },
            Intrinsic::Read | Intrinsic::ReadVolatile => {
                let value = self.load(pointer(a)?, result)?;
                self.check_aligned(a, result)?;
                value
            }
            Intrinsic::ReadUnaligned => {
                let slot = self.new_slot(result)?;
                let beside = self.slot_pointer(slot);
                self.copy(pointer(a)?, beside, result.size, 1)?;
                let value = self.load(beside, result)?;
                let to = self.place(here, to)?;
                self.store_in(to, result, value)?;
                self.free_slots(slot);
                return Ok(());
            }
            Intrinsic::Write | Intrinsic::WriteVolatile => {
                self.check_aligned(a, own(1))?;
                self.store(pointer(a)?, own(1), b)?;
                Given::Nothing
            }
            Intrinsic::WriteUnaligned => {
                let slot = self.new_slot(own(1))?;
                let beside = self.slot_pointer(slot);
                self.store(beside, own(1), b)?;
                self.copy(beside, pointer(a)?, own(1).size, 1)?;
                self.free_slots(slot);
                Given::Nothing
            }
            Intrinsic::Copy | Intrinsic::CopyApart => {
                let elem = self.ty_arg(of)?;
                let count = self.as_number(c, own(2))?;
                let size = elem.size.checked_mul(count).ok_or(Undefined::LeavesBlock)?;
                let (from, target) = (pointer(a)?, pointer(b)?);
                let apart = from.at.abs_diff(target.at) >= size;
                if (intrinsic == Intrinsic::CopyApart) && (from.base == target.base) && !apart {
                    return Err(Undefined::Overlap.into());
                }
                self.copy(from, target, size, elem.align)?;
                Given::Nothing
            }
            Intrinsic::Offset => {
                let by = self.offset_by(of, b, own(1))?;
                let from = pointer(a)?;
                let len = match from.base {
                    None if by == 0 => return self.give(here, to, result, a),
                    None | Some(Base::Fn(_) | Base::Vtable(_) | Base::Foreign(_)) => 0,
                    Some(_) if by == 0 => return self.give(here, to, result, a),
                    Some(_) => {
                        let (at, _) = self.reach(Pointer { at: 0, ..from }, 0, 1)?;
                        self.block(at).bytes.len() as u64
                    }
                };
                let moved = from.plus(by as u64);
                if from.base.is_none() || (moved.at > len) {
                    return Err(Undefined::LeavesBlock.into());
                }
                Given::One(moved)
            }
            Intrinsic::WrappingOffset => {
                let by = self.offset_by(of, b, own(1))?;
                let moved = pointer(a)?.plus(by as u64);
                return self.give_optional(here, to, result, (moved != Pointer::number(0)).then_some(moved));
            }
            Intrinsic::Slice => {
                let len = self.as_number(b, own(1))?;
                Given::Two(pointer(a)?, Meta::Len(len))
            }
            Intrinsic::PtrFromAddr => return Err(Why::Address.into()),
            Intrinsic::Dangling => word(self.ty_arg(of)?.align),
            Intrinsic::HeapAlloc => {
                let (size, align) = (self.as_number(a, own(0))?, self.as_number(b, own(1))?);
                let made = self.alloc(size, align)?;
                return self.give_optional(here, to, result, made);
            }
            Intrinsic::HeapFree => {
                let (size, align) = (self.as_number(b, own(1))?, self.as_number(c, own(2))?);
                self.free(pointer(a)?, size, align)?;
                Given::Nothing
            }
            Intrinsic::HeapResize => {
                let (size, align) = (self.as_number(b, own(1))?, self.as_number(c, own(2))?);
                let new = self.as_number(d, own(3))?;
                let from = pointer(a)?;
                self.check_block(from, size, align)?;
                let made = self.alloc(new, align)?;
                if let Some(made) = made {
                    self.copy(from, made, size.min(new), 1)?;
                    self.free(from, size, align)?;
                }
                return self.give_optional(here, to, result, made);
            }
            Intrinsic::MakeStatic => {
                let ty = self.named_ty(of)?;
                if let Some(Base::Heap(index)) = pointer(a)?.base {
                    let block = &mut self.heap[index as usize];
                    match block.state {
                        HeapState::Freed => return Err(Undefined::Freed.into()),
                        HeapState::Live | HeapState::Kept(_) => block.state = HeapState::Kept(ty),
                    }
                }
                Given::Nothing
            }

            // Compile-time code has one thread.
            Intrinsic::Fence => Given::Nothing,
            Intrinsic::AtomicLoad => self.load(pointer(a)?, result)?,
            Intrinsic::AtomicStore => {
                self.store(pointer(a)?, own(1), b)?;
                Given::Nothing
            }
            Intrinsic::AtomicSwap => {
                let before = self.load(pointer(a)?, result)?;
                self.store(pointer(a)?, own(1), b)?;
                before
            }
            Intrinsic::AtomicCompareExchange => {
                let before = self.load(pointer(a)?, own(1))?;
                let same = self.binary(BinOp::Compare(Compare::Eq), (before, own(1)), (b, own(1)))?;
                if self.as_number(same, own(1))? != 0 {
                    self.store(pointer(a)?, own(2), c)?;
                }
                return self.give_pair(here, to, result, before, same);
            }
            Intrinsic::AtomicAdd
            | Intrinsic::AtomicSub
            | Intrinsic::AtomicAnd
            | Intrinsic::AtomicOr
            | Intrinsic::AtomicXor => {
                let op = match intrinsic {
                    Intrinsic::AtomicAdd => BinOp::Add(Mode::Wrapping),
                    Intrinsic::AtomicSub => BinOp::Sub(Mode::Wrapping),
                    Intrinsic::AtomicAnd => BinOp::BitAnd,
                    Intrinsic::AtomicOr => BinOp::BitOr,
                    _ => BinOp::BitXor,
                };
                let before = self.load(pointer(a)?, result)?;
                let after = self.binary(op, (before, result), (b, own(1)))?;
                self.store(pointer(a)?, own(1), after)?;
                before
            }

            Intrinsic::Cast => self.convert(Convert::Number, a, own(0), result)?,
            Intrinsic::CountOnes => word(self.bits_of(a, own(0))?.0.count_ones().into()),
            Intrinsic::LeadingZeros => {
                let (number, bits) = self.bits_of(a, own(0))?;
                word((number.leading_zeros() - (64 - bits)).into())
            }
            Intrinsic::TrailingZeros => {
                let (number, bits) = self.bits_of(a, own(0))?;
                word(number.trailing_zeros().min(bits).into())
            }
            Intrinsic::SwapBytes => {
                let (number, bits) = self.bits_of(a, own(0))?;
                self.of_bits(number.swap_bytes() >> (64 - bits), own(0))
            }
            Intrinsic::ReverseBits => {
                let (number, bits) = self.bits_of(a, own(0))?;
                self.of_bits(number.reverse_bits() >> (64 - bits), own(0))
            }
            Intrinsic::RotateLeft | Intrinsic::RotateRight => {
                let (number, bits) = self.bits_of(a, own(0))?;
                let by = (self.as_number(b, own(1))? % u64::from(bits)) as u32;
                let left = if intrinsic == Intrinsic::RotateLeft { by } else { (bits - by) % bits };
                let turned = (u128::from(number) << left) | (u128::from(number) >> (bits - left));
                self.of_bits(turned as u64, own(0))
            }
            Intrinsic::OverflowingAdd | Intrinsic::OverflowingSub | Intrinsic::OverflowingMul => {
                let (x, y) = (self.number_in(a, own(0))?, self.number_in(b, own(1))?);
                let exact = match intrinsic {
                    Intrinsic::OverflowingAdd => Some(x + y),
                    Intrinsic::OverflowingSub => Some(x - y),
                    _ => x.checked_mul(y),
                };
                let wrapped = match intrinsic {
                    Intrinsic::OverflowingAdd => x + y,
                    Intrinsic::OverflowingSub => x - y,
                    _ => x.wrapping_mul(y),
                };
                let low = self.of_bits(wrapped as u64, own(0));
                let overflows = exact != Some(self.number_in(low, own(0))?);
                return self.give_pair(here, to, result, low, word(overflows.into()));
            }
            Intrinsic::WideningMul => {
                let ((x, bits), (y, _)) = (self.bits_of(a, own(0))?, self.bits_of(b, own(1))?);
                let whole = u128::from(x) * u128::from(y);
                let low = self.of_bits(whole as u64, own(0));
                let high = self.of_bits((whole >> bits) as u64, own(0));
                return self.give_pair(here, to, result, low, high);
            }
            Intrinsic::UncheckedNeg => self.unary(UnOp::Neg(Mode::Unchecked), a, own(0))?,
            Intrinsic::UncheckedAdd
            | Intrinsic::UncheckedSub
            | Intrinsic::UncheckedMul
            | Intrinsic::UncheckedDiv
            | Intrinsic::UncheckedRem
            | Intrinsic::UncheckedShl
            | Intrinsic::UncheckedShr => {
                let mode = Mode::Unchecked;
                let op = match intrinsic {
                    Intrinsic::UncheckedAdd => BinOp::Add(mode),
                    Intrinsic::UncheckedSub => BinOp::Sub(mode),
                    Intrinsic::UncheckedMul => BinOp::Mul(mode),
                    Intrinsic::UncheckedDiv => BinOp::Div(mode),
                    Intrinsic::UncheckedRem => BinOp::Rem(mode),
                    Intrinsic::UncheckedShl => BinOp::Shl(mode),
                    _ => BinOp::Shr(mode),
                };
                self.binary(op, (a, own(0)), (b, own(1)))?
            }

            Intrinsic::Sqrt => self.float(a, own(0), |x| each_float!(x, |x| x.sqrt()))?,
            Intrinsic::Floor => self.float(a, own(0), |x| each_float!(x, |x| x.floor()))?,
            Intrinsic::Ceil => self.float(a, own(0), |x| each_float!(x, |x| x.ceil()))?,
            Intrinsic::Round => self.float(a, own(0), |x| each_float!(x, |x| x.round()))?,
            Intrinsic::Trunc => self.float(a, own(0), |x| each_float!(x, |x| x.trunc()))?,
            Intrinsic::Abs => self.float(a, own(0), |x| each_float!(x, |x| x.abs()))?,
            Intrinsic::CopySign => {
                let sign = Float::of(self.as_number(b, own(1))?, own(1).size);
                self.float(a, own(0), |x| match (x, sign) {
                    (Float::F32(x), Float::F32(sign)) => Float::F32(x.copysign(sign)),
                    (Float::F64(x), Float::F64(sign)) => Float::F64(x.copysign(sign)),
                    (x, _) => x,
                })?
            }
            Intrinsic::MulAdd => {
                let by = Float::of(self.as_number(b, own(1))?, own(1).size);
                let more = Float::of(self.as_number(c, own(2))?, own(2).size);
                self.float(a, own(0), |x| match (x, by, more) {
                    (Float::F32(x), Float::F32(by), Float::F32(more)) => Float::F32(x.mul_add(by, more)),
                    (Float::F64(x), Float::F64(by), Float::F64(more)) => Float::F64(x.mul_add(by, more)),
                    (x, ..) => x,
                })?
            }
        };
        self.give(here, to, result, done)
    }

    // ---------------------------------------------------------------------
    // Results

    fn give(&mut self, here: &Here, to: PlaceId, info: &Info, given: Given) -> Run<()> {
        if info.size == 0 {
            return Ok(());
        }
        let to = self.place(here, to)?;
        self.store_in(to, info, given)
    }

    /// Writes an `Option` of a pointer.
    fn give_optional(&mut self, here: &Here, to: PlaceId, info: &Info, pointer: Option<Pointer>) -> Run<()> {
        let to = self.place(here, to)?;
        let held = self.db.held(info.ty);
        let Form::Union(Tags { none, some, .. }) = info.form else { return Err(Stop::Failed) };
        let (index, payload) = match pointer {
            Some(pointer) => (some, Given::One(pointer)),
            None => (none, Given::Nothing),
        };
        let own = self.info(held[index as usize])?;
        self.store_variant(to.pointer, info, index, payload, &own)
    }

    fn give_pair(&mut self, here: &Here, to: PlaceId, info: &Info, first: Given, second: Given) -> Run<()> {
        let to = self.place(here, to)?.pointer;
        let held = self.db.held(info.ty);
        for (index, given) in [first, second].into_iter().enumerate() {
            let own = self.info(held[index])?;
            self.store(to.plus(info.offset(index as u32)), &own, given)?;
        }
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Arguments

    /// The first type among the arguments of `of`.
    fn named_ty(&mut self, of: FnRef) -> Run<TyId> {
        let args = self.db.types.list(of.args).iter();
        args.copied().find_map(Arg::as_ty).ok_or(Stop::Failed)
    }

    fn ty_arg(&mut self, of: FnRef) -> Run<std::rc::Rc<Info>> {
        let ty = self.named_ty(of)?;
        self.info(ty)
    }

    /// How many bytes so many elements of the type of `of` are.
    fn offset_by(&mut self, of: FnRef, count: Given, info: &Info) -> Run<i64> {
        let size = self.ty_arg(of)?.size;
        let count = self.number_in(count, info)?;
        let by = count.checked_mul(size.into()).and_then(|by| i64::try_from(by).ok());
        by.ok_or_else(|| Undefined::LeavesBlock.into())
    }

    /// The bits of an integer, and how many there are.
    fn bits_of(&mut self, given: Given, info: &Info) -> Run<(u64, u32)> {
        let Form::Int { bits, .. } = info.form else { return Err(Stop::Failed) };
        Ok((widen(self.as_number(given, info)?, bits, false) as u64, bits))
    }

    fn of_bits(&self, number: u64, info: &Info) -> Given {
        let (signed, bits) = match info.form {
            Form::Int { signed, bits } => (signed, bits),
            _ => (false, 64),
        };
        word(cut(widen(number, bits, signed) as u64, info.size))
    }

    fn float(&mut self, given: Given, info: &Info, f: impl FnOnce(Float) -> Float) -> Run<Given> {
        let x = Float::of(self.as_number(given, info)?, info.size);
        Ok(word(f(x).bits()))
    }

    pub fn text(&mut self, given: Given) -> Run<String> {
        let Given::Two(pointer, Meta::Len(len)) = given else { return Err(Stop::Failed) };
        if len == 0 {
            return Ok(String::new());
        }
        let (at, offset) = self.reach(pointer, len, 1)?;
        let block = self.block(at);
        let end = offset + (len as usize);
        if !block.is_known(offset, len as usize) {
            return unreadable(Err(super::memory::Unreadable::Unknown));
        }
        Ok(String::from_utf8_lossy(&block.bytes[offset..end]).into_owned())
    }

    fn check_aligned(&mut self, given: Given, info: &Info) -> Run<()> {
        let pointer = pointer(given)?;
        match (info.size > 0) || pointer.at.is_multiple_of(info.align) {
            true => Ok(()),
            false => Err(Undefined::Misaligned(info.align).into()),
        }
    }

    // ---------------------------------------------------------------------
    // The heap

    /// A block of the heap. `None` when there is not so much memory.
    fn alloc(&mut self, size: u64, align: u64) -> Run<Option<Pointer>> {
        if (size == 0) || !align.is_power_of_two() {
            return Err(Undefined::WrongLayout.into());
        }
        let size = usize::try_from(size).unwrap_or(usize::MAX);
        if !self.take_bytes(size) {
            return Ok(None);
        }
        self.heap.push(HeapBlock {
            block: Block::new(size, align),
            state: HeapState::Live,
        });
        Ok(Some(Pointer::to(Base::Heap(self.heap.len() as u32 - 1))))
    }

    /// The live block that `pointer` is the start of, which was made with this
    /// size and alignment.
    fn check_block(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<usize> {
        let Some(Base::Heap(index)) = pointer.base else { return Err(Undefined::NotABlock.into()) };
        if pointer.at != 0 {
            return Err(Undefined::NotABlock.into());
        }
        let own = &self.heap[index as usize];
        match own.state {
            HeapState::Freed => return Err(Undefined::Freed.into()),
            HeapState::Kept(_) => return Err(Undefined::KeptBlock.into()),
            HeapState::Live => {}
        }
        match (own.block.bytes.len() as u64 == size) && (own.block.align == align) {
            true => Ok(index as usize),
            false => Err(Undefined::WrongLayout.into()),
        }
    }

    pub fn free(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<()> {
        let index = self.check_block(pointer, size, align)?;
        let own = &mut self.heap[index];
        own.state = HeapState::Freed;
        self.taken.bytes -= own.block.bytes.len();
        own.block = Block::default();
        Ok(())
    }
}

fn word(number: u64) -> Given {
    Given::One(Pointer::number(number))
}

fn pointer(given: Given) -> Run<Pointer> {
    match given {
        Given::One(pointer) | Given::Two(pointer, _) => Ok(pointer),
        _ => Err(Stop::Failed),
    }
}

const _: () = assert!(WORD == 8);
