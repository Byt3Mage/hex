//! What `core` does through a builtin without a body. The ones that code does all the time have
//! instructions of their own (`lower`), and come here only for a type that the code computed.

use super::{
    Pointer, Run, Stop, To, Undefined, Why,
    code::{Argument, Kind},
    info::{Form, Info, Tags},
    ops::{self, Float, each_float},
    run::Machine,
    values::{Given, Meta, cut, widen},
};
use crate::{
    bodies::tree::FnRef,
    mir::{BinOp, Compare, Mode, UnOp, instance::Intrinsic},
    spirv::{Checks, math},
    types::{
        ty::{Arg, TyId},
        values,
    },
};

impl Machine<'_> {
    /// Does `intrinsic` with `given`, which `args` say the types of. What it gives is of the type
    /// `result`, and is at `to` when it is in memory and this gives nothing.
    pub fn intrinsic(
        &mut self,
        intrinsic: Intrinsic,
        of: FnRef,
        given: [Given; 5],
        args: &[Argument],
        result: &Info,
        to: Option<Pointer>,
    ) -> Run<Given> {
        let [a, b, c, d, _] = given;
        let own = |index: usize| -> &Info { &args[index].info };
        Ok(match intrinsic {
            Intrinsic::SizeOf => word(self.ty_arg(of)?.size),
            Intrinsic::AlignOf => word(self.ty_arg(of)?.align),
            Intrinsic::TypeName => {
                let ty = self.named_ty(of)?;
                let name = self.db.show(ty);
                let name = self.db.interner.intern(&name);
                let id = self.db.text_data(name, false);
                let len = self.db.data(id).bytes().len() as u64;
                Given::Two(Pointer::to(To::Data(id)), Meta::Len(len))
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
                let second = args.get(1).map_or(own(0), |own| &own.info);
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
                let from = self.push(own(0))?;
                self.store(from, own(0), a)?;
                let target = self.push(result)?;
                self.copy(from, target, result.size, 1)?;
                self.load(target, result)?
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
            Intrinsic::TargetArch => word(self.db.target().arch as u64),
            Intrinsic::TargetOs => word(self.db.target().os as u64),
            Intrinsic::TargetFeatures => word(self.db.target().features.bits()),
            Intrinsic::IsComptime => word(1),
            Intrinsic::ShaderCode => {
                let entries = self.push(own(0))?;
                self.store(entries, own(0), a)?;
                let entries = self.keep(entries, own(0))?;
                let checks = match self.number_in(b, own(1))? {
                    // A debug build has them all the same (spec 14.9.24).
                    0 if !self.db.is_debug => Checks::None,
                    0 | 1 => Checks::Leave,
                    // Nothing, for a build whose shaders do not report
                    _ if !self.db.is_debug => return Ok(Given::Two(Pointer::to(To::Nothing), Meta::Len(0))),
                    _ => Checks::Report,
                };
                match self.db.shader(entries, own(0).ty, checks) {
                    Some((words, count)) => Given::Two(Pointer::to(To::Data(words)), Meta::Len(count)),
                    None => return Err(Stop::Failed),
                }
            }
            Intrinsic::ShaderVariable
            | Intrinsic::ShaderAddress
            | Intrinsic::ShaderReport
            | Intrinsic::ShaderLeave
            | Intrinsic::ShaderHasChecks
            | Intrinsic::ShaderWave => {
                return Err(Why::OnlyInShader.into());
            }

            Intrinsic::QuoteScope
            | Intrinsic::QuoteText
            | Intrinsic::QuotePut
            | Intrinsic::NewTokens
            | Intrinsic::LiteralTokens
            | Intrinsic::JoinTokens
            | Intrinsic::HasTokens
            | Intrinsic::NextToken
            | Intrinsic::TokenText
            | Intrinsic::TokensSource
            | Intrinsic::TokensPart
            | Intrinsic::ReadTokens
            | Intrinsic::GivenItem
            | Intrinsic::NameTokens
            | Intrinsic::DocTokens
            | Intrinsic::TextTokens
            | Intrinsic::ShownTokens
            | Intrinsic::FailAt
            | Intrinsic::FailInText
            | Intrinsic::FailAtCall => self.macro_intrinsic(intrinsic, given, args)?,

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
                let beside = self.push(result)?;
                self.copy(pointer(a)?, beside, result.size, 1)?;
                self.load(beside, result)?
            }
            Intrinsic::Write | Intrinsic::WriteVolatile => {
                self.check_aligned(a, own(1))?;
                self.store(pointer(a)?, own(1), b)?;
                Given::Nothing
            }
            Intrinsic::WriteUnaligned => {
                let beside = self.push(own(1))?;
                self.store(beside, own(1), b)?;
                self.copy(beside, pointer(a)?, own(1).size, 1)?;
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
            Intrinsic::CompareBytes => {
                let size = self.as_number(c, own(2))?;
                let memory = &self.db.eval.memory;
                let order = if size == 0 {
                    0
                } else {
                    let [a, b] = [pointer(a)?, pointer(b)?].map(|own| memory.reach(own, size, 1));
                    memory.bytes(a?)?.cmp(memory.bytes(b?)?) as i32
                };
                Given::One(Pointer::number(u64::from(order as u32)))
            }
            Intrinsic::Offset => {
                let by = self.offset_by(of, b, own(1))?;
                Given::One(self.offset(pointer(a)?, Some(by))?)
            }
            Intrinsic::WrappingOffset => {
                let by = self.offset_by(of, b, own(1))?;
                let moved = pointer(a)?.plus(by as u64);
                self.give_optional(to, result, (moved != Pointer::number(0)).then_some(moved))?
            }
            Intrinsic::Slice => {
                let len = self.as_number(b, own(1))?;
                Given::Two(pointer(a)?, Meta::Len(len))
            }
            Intrinsic::PtrFromAddr => return Err(Why::Address.into()),
            Intrinsic::Dangling => word(self.ty_arg(of)?.align),
            Intrinsic::HeapAlloc => {
                let (size, align) = (self.as_number(a, own(0))?, self.as_number(b, own(1))?);
                let made = self.db.eval.memory.alloc(size, align)?;
                self.give_optional(to, result, made)?
            }
            Intrinsic::HeapFree => {
                let (size, align) = (self.as_number(b, own(1))?, self.as_number(c, own(2))?);
                self.db.eval.memory.free(pointer(a)?, size, align)?;
                Given::Nothing
            }
            Intrinsic::HeapResize => {
                let (size, align) = (self.as_number(b, own(1))?, self.as_number(c, own(2))?);
                let new = self.as_number(d, own(3))?;
                let from = pointer(a)?;
                self.db.eval.memory.check_freed(from, size, align)?;
                let made = self.db.eval.memory.alloc(new, align)?;
                if let Some(made) = made {
                    self.copy(from, made, size.min(new), 1)?;
                    self.db.eval.memory.free(from, size, align)?;
                }
                self.give_optional(to, result, made)?
            }
            Intrinsic::MakeStatic => {
                let info = self.ty_arg(of)?;
                let changes = self.changes(&info);
                self.db.eval.memory.make_static(pointer(a)?, changes)?;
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
                let same = self.combine(BinOp::Compare(Compare::Eq), before, b, own(1))?;
                if pointer(same)? != Pointer::number(0) {
                    self.store(pointer(a)?, own(2), c)?;
                }
                self.give_pair(to, result, before, same)?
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
                let after = self.combine(op, before, b, own(1))?;
                self.store(pointer(a)?, own(1), after)?;
                before
            }

            Intrinsic::Cast => {
                let (Some(from), Some(to)) = (Kind::of(own(0)), Kind::of(result)) else { return Err(Stop::Failed) };
                let value = from.widen(self.as_number(a, own(0))?);
                word(to.stored(ops::convert(from, to, value)))
            }
            Intrinsic::IsIn => {
                let ty = self.named_ty(of)?;
                let value = self.number_in(a, own(0))?;
                word(values::fits(self.db, value, ty).into())
            }
            Intrinsic::NarrowUnchecked => {
                let value = self.number_in(a, own(0))?;
                if !values::fits(self.db, value, result.ty) {
                    return Err(self.invalid(value.to_string(), result));
                }
                a
            }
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
                self.give_pair(to, result, low, word(overflows.into()))?
            }
            Intrinsic::WideningMul => {
                let ((x, bits), (y, _)) = (self.bits_of(a, own(0))?, self.bits_of(b, own(1))?);
                let whole = u128::from(x) * u128::from(y);
                let low = self.of_bits(whole as u64, own(0));
                let high = self.of_bits((whole >> bits) as u64, own(0));
                self.give_pair(to, result, low, high)?
            }
            Intrinsic::UncheckedNeg => {
                let kind = Kind::of(own(0)).ok_or(Stop::Failed)?;
                let value = kind.widen(self.as_number(a, own(0))?);
                word(kind.stored(ops::unary(UnOp::Neg(Mode::Unchecked), kind, value)?))
            }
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
                self.combine(op, a, b, own(0))?
            }

            Intrinsic::ShaderMath => {
                let number = self.db.comptime_number(of).ok_or(Stop::Failed)?;
                let y = if args.len() == 2 { self.as_number(b, own(1))? } else { 0 };
                let [x, y] = [self.as_number(a, own(0))?, y].map(|bits| f32::from_bits(bits as u32).into());
                let made = math::early(number as u32, x, y).ok_or(Why::OnlyInShader)?;
                word((made as f32).to_bits().into())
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
                self.float(a, own(0), |x| x.mul_add(by, more))?
            }
            Intrinsic::Lanes(_) => return Err(Stop::Failed),
        })
    }

    // ---------------------------------------------------------------------
    // Results

    /// Writes an `Option` of a pointer.
    fn give_optional(&mut self, to: Option<Pointer>, info: &Info, pointer: Option<Pointer>) -> Run<Given> {
        let to = to.ok_or(Stop::Failed)?;
        let held = self.db.held(info.ty);
        let Form::Union(Tags { none, some, .. }) = info.form else { return Err(Stop::Failed) };
        let (index, payload) = match pointer {
            Some(pointer) => (some, Given::One(pointer)),
            None => (none, Given::Nothing),
        };
        let own = self.info(held[index as usize])?;
        self.store_variant(to, info, index, payload, &own)?;
        Ok(Given::Nothing)
    }

    fn give_pair(&mut self, to: Option<Pointer>, info: &Info, first: Given, second: Given) -> Run<Given> {
        let to = to.ok_or(Stop::Failed)?;
        let held = self.db.held(info.ty);
        for (index, given) in [first, second].into_iter().enumerate() {
            let own = self.info(held[index])?;
            self.store(to.plus(info.offset(index as u32)), &own, given)?;
        }
        Ok(Given::Nothing)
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
        let at = self.reach(pointer, len, 1)?;
        Ok(String::from_utf8_lossy(self.db.eval.memory.bytes(at)?).into_owned())
    }

    fn check_aligned(&mut self, given: Given, info: &Info) -> Run<()> {
        let pointer = pointer(given)?;
        match (info.size > 0) || pointer.at.is_multiple_of(info.align) {
            true => Ok(()),
            false => Err(Undefined::Misaligned(info.align).into()),
        }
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
