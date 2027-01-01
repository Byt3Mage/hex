//! What `core` leaves to the compiler (spec 13.2).

use hex_syntax::symbol::Symbol;

use super::{Lower, Lowering, Pointer, Root, Spot, Which};
use crate::{
    bodies::tree::FnRef,
    mir::{Compare, Mode, Operand, PlaceId, Trap, UnOp, instance::Intrinsic},
    spirv::{
        Checks,
        module::{Id, Outside, Ty, capability, math, op, order, scope, storage},
        report::{How, Shown, value_word},
        shape::{Int, Kind, is_blank, not_shared, not_zero},
    },
    types::ty::{Arg, TyId, TyKind},
};

/// What is said of a read or a write that others do not see happen in parts, or not at all
const VOLATILE: u32 = 0x1;

impl Lower<'_> {
    pub(super) fn intrinsic(&mut self, intrinsic: Intrinsic, of: FnRef, args: &[Operand], to: PlaceId) -> Lowering<()> {
        let ty = self.place_ty(to);
        if intrinsic.has_lanes()
            && let Some(lanes) = self.lanes_of(args[0])?
        {
            let to = self.place(to)?.spot;
            return self.intrinsic_of_lanes(lanes, intrinsic, args, to);
        }
        match intrinsic {
            Intrinsic::SizeOf | Intrinsic::AlignOf => {
                let own = self.named_ty(of)?;
                let shape = self.shape(own)?;
                let value = if intrinsic == Intrinsic::SizeOf { shape.info.size } else { shape.info.align };
                self.give_known(to, ty, value)
            }
            Intrinsic::TypeId => {
                let own = self.named_ty(of)?;
                let id = self.db.type_id(own);
                self.give_known(to, ty, id)
            }
            Intrinsic::TypeName => {
                let own = self.named_ty(of)?;
                let name = self.db.show(own);
                let len = name.len() as u32;
                let name = self.db.interner.intern(&name);
                let pointer = self.text(name, len, len)?;
                self.give_pointer(to, pointer)
            }
            Intrinsic::TargetArch => self.give_known(to, ty, self.db.target().arch as u64),
            Intrinsic::TargetOs => self.give_known(to, ty, self.db.target().os as u64),
            Intrinsic::TargetFeatures => self.give_known(to, ty, self.db.target().features.bits()),
            Intrinsic::IsComptime => self.give_known(to, ty, 0),
            Intrinsic::Leak
            | Intrinsic::NoteText
            | Intrinsic::NoteEnd
            | Intrinsic::MakeStatic
            | Intrinsic::Assume
            | Intrinsic::Prefetch => Ok(()),
            Intrinsic::Expect | Intrinsic::NarrowUnchecked => {
                let to = self.place(to)?.spot;
                self.put_as(args[0], ty, to)
            }
            Intrinsic::Bitcast => {
                if self.shape(ty)?.leaves.is_empty() {
                    return Ok(());
                }
                let to = self.place(to)?.spot;
                self.bitcast(args[0], ty, to)
            }
            // Nothing runs after these, and `inline` ends the block.
            Intrinsic::Panic => {
                let text = self.known_text(args[0])?.unwrap_or_default();
                self.end_with(Trap::Panic, How::Plain, text, Vec::new());
                Ok(())
            }
            Intrinsic::ShaderReport => self.report_values(args),
            Intrinsic::OutOfBounds => self.end_by(Trap::Bounds),
            Intrinsic::CharBoundary => self.end_by(Trap::CharBoundary),
            Intrinsic::OutOfMemory => self.end_by(Trap::OutOfMemory),
            Intrinsic::Overflow => self.end_by(Trap::Overflow),
            Intrinsic::Unreachable => Ok(()),
            // `inline` ends the block here, too. In a shader that reports, another thread said why.
            Intrinsic::ShaderLeave => Ok(()),
            Intrinsic::ShaderHasChecks => self.give_known(to, ty, (self.checks != Checks::None).into()),
            Intrinsic::ShaderWave => self.wave(of, args[0], to),
            Intrinsic::ShaderMath => {
                let Some(number) = self.db.comptime_number(of) else {
                    return self.mistake("a function of the GPU without its number");
                };
                let mut given = Vec::with_capacity(args.len());
                for &arg in args {
                    let (own, Kind::Float(Ty::F32)) = self.number_of(arg)? else {
                        return self.wrong("the functions of a GPU are for `f32`");
                    };
                    given.push(own);
                }
                let made = self.math(number as u32, Ty::F32, &given);
                self.give(to, made)
            }
            Intrinsic::ShaderCode => self.wrong("a shader is made in a shader"),
            Intrinsic::ShaderVariable => {
                let pointer = self.outside(of)?;
                self.give_pointer(to, pointer)
            }
            Intrinsic::ShaderAddress => {
                let own = self.named_ty(of)?;
                self.is_shared(own)?;
                let (at, _) = self.number_of(args[0])?;
                self.give_pointer(to, Pointer { root: Root::Memory, at, len: None })
            }
            Intrinsic::HeapAlloc | Intrinsic::HeapFree | Intrinsic::HeapResize => {
                self.wrong("a shader has no heap, and this needs one")
            }

            // Memory.
            Intrinsic::Len => {
                let pointer = self.pointer_of(args[0])?;
                let Some(len) = pointer.len else { return self.mistake("the length of what has none") };
                self.give(to, len)
            }
            Intrinsic::Read | Intrinsic::ReadVolatile | Intrinsic::ReadUnaligned => {
                if self.shape(ty)?.leaves.is_empty() {
                    return Ok(());
                }
                let from = self.pointed(args[0])?;
                self.is_aligned(intrinsic == Intrinsic::ReadUnaligned, ty, from)?;
                let to = self.place(to)?.spot;
                self.as_volatile(intrinsic == Intrinsic::ReadVolatile, |this| {
                    this.copy_apart(ty, from, to)
                })
            }
            Intrinsic::Write | Intrinsic::WriteVolatile | Intrinsic::WriteUnaligned => {
                let own = self.operand_ty(args[1]);
                if self.shape(own)?.leaves.is_empty() {
                    return Ok(());
                }
                let to = self.pointed(args[0])?;
                self.is_aligned(intrinsic == Intrinsic::WriteUnaligned, own, to)?;
                self.as_volatile(intrinsic == Intrinsic::WriteVolatile, |this| {
                    let made = this.apart(own, &[args[1]], to)?;
                    this.put(own, args[1], made)?;
                    this.copy(own, made, to)
                })
            }
            Intrinsic::Copy | Intrinsic::CopyApart => self.copy_many(intrinsic == Intrinsic::Copy, of, args),
            Intrinsic::CompareBytes => {
                let made = self.compare_bytes(args)?;
                self.give(to, made)
            }
            Intrinsic::Offset | Intrinsic::WrappingOffset => {
                let own = self.named_ty(of)?;
                let pointer = self.pointer_of(args[0])?;
                let (by, _) = self.number_of(args[1])?;
                let pointer = self.moved(own, pointer, by)?;
                self.give_pointer(to, pointer)
            }
            Intrinsic::Slice => {
                let pointer = self.pointer_of(args[0])?;
                let (len, _) = self.number_of(args[1])?;
                self.give_pointer(to, Pointer { len: Some(len), ..pointer })
            }
            Intrinsic::Dangling => {
                let at = self.u32(0);
                self.give_pointer(to, Pointer { root: Root::Nothing, at, len: None })
            }
            Intrinsic::PtrFromAddr => {
                self.wrong("a shader cannot make a pointer of a `usize`; `core::spirv::at` takes an address of the GPU")
            }
            Intrinsic::Same => {
                let made = match self.compare_pointers(Compare::Eq, args[0], args[1])? {
                    Some(made) => made,
                    None => {
                        let ((a, kind), (b, _)) = (self.number_of(args[0])?, self.number_of(args[1])?);
                        self.compare(Compare::Eq, kind, a, b)
                    }
                };
                self.give(to, made)
            }

            // Atomics.
            Intrinsic::Fence => {
                let order = self.order(args[0])?;
                if order != 0 {
                    self.leave();
                    let (scope, order) = (self.u32(scope::QUEUE_FAMILY), self.u32(order));
                    self.write_waiting();
                    self.remembered.clear();
                    self.act(op::MEMORY_BARRIER, &[scope.0, order.0]);
                }
                Ok(())
            }
            Intrinsic::AtomicLoad
            | Intrinsic::AtomicStore
            | Intrinsic::AtomicSwap
            | Intrinsic::AtomicCompareExchange
            | Intrinsic::AtomicAdd
            | Intrinsic::AtomicSub
            | Intrinsic::AtomicAnd
            | Intrinsic::AtomicOr
            | Intrinsic::AtomicXor => self.atomic(intrinsic, args, to),

            Intrinsic::Lanes(what) => self.lanes(what, of, args, to),

            // Numbers.
            Intrinsic::IsIn => {
                let own = self.named_ty(of)?;
                let number = self.number_of(args[0])?;
                let made = self.is_in(own, number)?;
                self.give(to, made)
            }
            Intrinsic::OverflowingAdd | Intrinsic::OverflowingSub | Intrinsic::OverflowingMul => {
                let own = match intrinsic {
                    Intrinsic::OverflowingAdd => op::I_ADD,
                    Intrinsic::OverflowingSub => op::I_SUB,
                    _ => op::I_MUL,
                };
                let (int, a) = self.int_of(args[0])?;
                let (_, b) = self.int_of(args[1])?;
                let (made, over) = self.overflowing(own, int, a, b);
                self.give_two(to, made, over)
            }
            Intrinsic::WideningMul => {
                let (int, a) = self.int_of(args[0])?;
                let (_, b) = self.int_of(args[1])?;
                let (a, b) = (self.bare(int, a), self.bare(int, b));
                let bare = Int { signed: false, ..int };
                let (low, high) = self.whole_product(bare, a, b);
                let high = match int.is_whole() {
                    true => high,
                    false => {
                        let ty = int.ty();
                        let up = self.module.number(ty, u64::from((8 * ty.bytes()) - int.bits));
                        let down = self.module.number(ty, int.bits.into());
                        let high = self.int(op::SHIFT_LEFT_LOGICAL, ty, high, up);
                        let rest = self.int(op::SHIFT_RIGHT_LOGICAL, ty, low, down);
                        self.int(op::BITWISE_OR, ty, high, rest)
                    }
                };
                let (low, high) = (self.cut(int, low), self.cut(int, high));
                self.give_two(to, low, high)
            }
            _ => {
                let mut numbers = Vec::with_capacity(args.len());
                for &arg in args {
                    numbers.push(self.number_of(arg)?);
                }
                let kind = self.kind(ty)?;
                let made = self.number_intrinsic(intrinsic, &numbers, kind)?;
                self.give(to, made)
            }
        }
    }

    // ---------------------------------------------------------------------
    // Numbers

    /// What an intrinsic on numbers gives, which is of the kind `result`
    pub(super) fn number_intrinsic(&mut self, intrinsic: Intrinsic, args: &[(Id, Kind)], result: Kind) -> Lowering<Id> {
        use crate::mir::BinOp;
        let (a, kind) = args[0];
        let mode = Mode::Unchecked;
        let binary = match intrinsic {
            Intrinsic::UncheckedAdd => Some(BinOp::Add(mode)),
            Intrinsic::UncheckedSub => Some(BinOp::Sub(mode)),
            Intrinsic::UncheckedMul => Some(BinOp::Mul(mode)),
            Intrinsic::UncheckedDiv => Some(BinOp::Div(mode)),
            Intrinsic::UncheckedRem => Some(BinOp::Rem(mode)),
            Intrinsic::UncheckedShl => Some(BinOp::Shl(mode)),
            Intrinsic::UncheckedShr => Some(BinOp::Shr(mode)),
            _ => None,
        };
        if let Some(op) = binary {
            return Ok(self.binary(op, args[0], args[1])?.0);
        }
        if let Kind::Float(ty) = kind {
            let own = match intrinsic {
                Intrinsic::Sqrt => math::SQRT,
                Intrinsic::Floor => math::FLOOR,
                Intrinsic::Ceil => math::CEIL,
                Intrinsic::Trunc => math::TRUNC,
                Intrinsic::Abs => math::F_ABS,
                Intrinsic::Round => return Ok(self.round(ty, a)),
                Intrinsic::CopySign => return Ok(self.copy_sign(ty, a, args[1].0)),
                Intrinsic::MulAdd => return Ok(self.math(math::FMA, ty, &[a, args[1].0, args[2].0])),
                Intrinsic::UncheckedNeg => return Ok(self.unary(UnOp::Neg(mode), args[0])?.0),
                Intrinsic::Cast => return Ok(self.convert_number(args[0], result)?.0),
                _ => return self.mistake("an intrinsic of integers on a float"),
            };
            return Ok(self.math(own, ty, &[a]));
        }
        if intrinsic == Intrinsic::Cast {
            return Ok(self.convert_number(args[0], result)?.0);
        }
        let Kind::Int(int) = kind else { return self.mistake("an intrinsic on what is no number") };
        let ty = int.ty();
        Ok(match intrinsic {
            Intrinsic::UncheckedNeg => self.unary(UnOp::Neg(mode), args[0])?.0,
            Intrinsic::CountOnes => {
                let own = self.bare(int, a);
                let count = self.by_words(ty, own, |this, word| this.make(op::BIT_COUNT, Ty::U32, &[word]));
                let count = match count {
                    (low, Some(high)) => self.int(op::I_ADD, Ty::U32, low, high),
                    (count, None) => count,
                };
                self.count_as(count, result)?
            }
            Intrinsic::LeadingZeros => {
                let own = self.bare(int, a);
                let last = self.u32(31);
                // The number of the highest bit is -1 for 0.
                let zeros = |this: &mut Self, word: Id| {
                    let top = this.math(math::FIND_U_MSB, Ty::U32, &[word]);
                    this.int(op::I_SUB, Ty::U32, last, top)
                };
                let count = match self.by_words(ty, own, zeros) {
                    (low, Some(high)) => {
                        let half = self.u32(32);
                        let is_empty = self.compare_int(op::I_EQUAL, Ty::U32, high, half);
                        let all = self.int(op::I_ADD, Ty::U32, low, half);
                        self.select(is_empty, Ty::U32, all, high)
                    }
                    (count, None) => count,
                };
                let above = self.u32((8 * ty.bytes()) - int.bits);
                let count = self.int(op::I_SUB, Ty::U32, count, above);
                self.count_as(count, result)?
            }
            Intrinsic::TrailingZeros => {
                let zeros = |this: &mut Self, word: Id| this.math(math::FIND_I_LSB, Ty::U32, &[word]);
                let own = self.bare(int, a);
                let none = self.u32(u32::MAX);
                let count = match self.by_words(ty, own, zeros) {
                    (low, Some(high)) => {
                        let half = self.u32(32);
                        let is_empty = self.compare_int(op::I_EQUAL, Ty::U32, low, none);
                        let is_zero = self.compare_int(op::I_EQUAL, Ty::U32, high, none);
                        let above = self.int(op::I_ADD, Ty::U32, high, half);
                        let above = self.select(is_zero, Ty::U32, none, above);
                        self.select(is_empty, Ty::U32, above, low)
                    }
                    (count, None) => count,
                };
                let all = self.u32(int.bits);
                let is_zero = self.compare_int(op::I_EQUAL, Ty::U32, count, none);
                let count = self.select(is_zero, Ty::U32, all, count);
                self.count_as(count, result)?
            }
            Intrinsic::SwapBytes => {
                let own = self.bare(int, a);
                let mut made = self.module.number(ty, 0);
                let bytes = int.bits / 8;
                let mask = self.module.number(ty, 0xff);
                for index in 0..bytes {
                    let down = self.module.number(ty, (8 * index).into());
                    let up = self.module.number(ty, (8 * (bytes - 1 - index)).into());
                    let byte = self.int(op::SHIFT_RIGHT_LOGICAL, ty, own, down);
                    let byte = self.int(op::BITWISE_AND, ty, byte, mask);
                    let byte = self.int(op::SHIFT_LEFT_LOGICAL, ty, byte, up);
                    made = self.int(op::BITWISE_OR, ty, made, byte);
                }
                self.cut(int, made)
            }
            Intrinsic::ReverseBits => {
                let turned = self.by_words(ty, a, |this, word| this.make(op::BIT_REVERSE, Ty::U32, &[word]));
                let made = match turned {
                    // The halves change places.
                    (low, Some(high)) => self.join_words(high, low),
                    (made, None) => made,
                };
                let down = self.module.number(ty, u64::from((8 * ty.bytes()) - int.bits));
                let made = self.int(op::SHIFT_RIGHT_LOGICAL, ty, made, down);
                self.cut(int, made)
            }
            Intrinsic::RotateLeft | Intrinsic::RotateRight => {
                let (by, Kind::Int(count)) = args[1] else { return self.mistake("how far to rotate") };
                let all = self.module.number(count.ty(), int.bits.into());
                let by = self.int(op::U_MOD, count.ty(), by, all);
                let whole = Int {
                    signed: false,
                    bits: 8 * ty.bytes(),
                    bytes: ty.bytes().into(),
                };
                let (by, _) = self.convert_number((by, Kind::Int(count)), Kind::Int(whole))?;
                let own = self.bare(int, a);
                let bits = self.module.number(ty, int.bits.into());
                let rest = self.int(op::I_SUB, ty, bits, by);
                let rest = self.int(op::U_MOD, ty, rest, bits);
                let (up, down) = if intrinsic == Intrinsic::RotateLeft { (by, rest) } else { (rest, by) };
                let up = self.int(op::SHIFT_LEFT_LOGICAL, ty, own, up);
                let down = self.int(op::SHIFT_RIGHT_LOGICAL, ty, own, down);
                let made = self.int(op::BITWISE_OR, ty, up, down);
                self.cut(int, made)
            }
            _ => {
                let what = format!("the intrinsic {intrinsic:?}");
                return self.mistake(&what);
            }
        })
    }

    /// What `each` gives for the word of 32 bits that `value` is, or for its lower and its upper one
    fn by_words(&mut self, ty: Ty, value: Id, mut each: impl FnMut(&mut Self, Id) -> Id) -> (Id, Option<Id>) {
        if ty != Ty::U64 {
            return (each(self, value), None);
        }
        let (low, high) = self.split_words(value);
        (each(self, low), Some(each(self, high)))
    }

    /// A number of bits as what the function gives
    fn count_as(&mut self, count: Id, result: Kind) -> Lowering<Id> {
        Ok(self.convert_number((count, Kind::Int(Int::U32)), result)?.0)
    }

    /// The nearest whole number, and of two, the one further from zero
    fn round(&mut self, ty: Ty, a: Id) -> Id {
        let float = |this: &mut Self, value: f64| match ty {
            Ty::F64 => this.module.number(ty, value.to_bits()),
            _ => this.module.number(ty, (value as f32).to_bits().into()),
        };
        let (half, one) = (float(self, 0.5), float(self, 1.0));
        let whole = self.math(math::TRUNC, ty, &[a]);
        let rest = self.make(op::F_SUB, ty, &[a, whole]);
        let rest = self.math(math::F_ABS, ty, &[rest]);
        let goes_on = self.make(op::F_GREATER_EQUAL, Ty::Bool, &[rest, half]);
        let step = self.copy_sign(ty, one, a);
        let next = self.make(op::F_ADD, ty, &[whole, step]);
        self.select(goes_on, ty, next, whole)
    }

    /// `a` with the sign of `b`
    fn copy_sign(&mut self, ty: Ty, a: Id, b: Id) -> Id {
        let int = Ty::uint(ty.bytes().into());
        let top = 1_u64 << ((8 * ty.bytes()) - 1);
        let (sign, rest) = (self.module.number(int, top), self.module.number(int, top - 1));
        let (a, b) = (self.make(op::BITCAST, int, &[a]), self.make(op::BITCAST, int, &[b]));
        let (a, b) = (
            self.int(op::BITWISE_AND, int, a, rest),
            self.int(op::BITWISE_AND, int, b, sign),
        );
        let made = self.int(op::BITWISE_OR, int, a, b);
        self.make(op::BITCAST, ty, &[made])
    }

    fn int_of(&mut self, operand: Operand) -> Lowering<(Int, Id)> {
        match self.number_of(operand)? {
            (value, Kind::Int(int)) => Ok((int, value)),
            _ => self.mistake("an intrinsic on what is no integer"),
        }
    }

    // ---------------------------------------------------------------------
    // Memory

    fn pointed(&mut self, pointer: Operand) -> Lowering<Spot> {
        let pointer = self.pointer_of(pointer)?;
        Ok(self.behind(pointer).spot)
    }

    /// Memory of the GPU is only reached where numbers are aligned.
    fn is_aligned(&mut self, may_not_be: bool, ty: TyId, at: Spot) -> Lowering<()> {
        match at {
            Spot::Memory { .. } if may_not_be && (self.shape(ty)?.info.align > 1) => self.wrong(
                "a shader cannot reach memory of the GPU where a value may not be aligned; read its bytes instead",
            ),
            _ => Ok(()),
        }
    }

    fn as_volatile(&mut self, is_volatile: bool, act: impl FnOnce(&mut Self) -> Lowering<()>) -> Lowering<()> {
        self.access = if is_volatile { VOLATILE } else { 0 };
        let made = act(self);
        self.access = 0;
        made
    }

    /// Copies a value, by way of a variable when both places are in memory of the GPU, where one
    /// may be in the other.
    fn copy_apart(&mut self, ty: TyId, from: Spot, to: Spot) -> Lowering<()> {
        if let (Spot::Memory { .. }, Spot::Memory { .. }) = (from, to) {
            let between = self.temporary(ty)?;
            self.copy(ty, from, between)?;
            return self.copy(ty, between, to);
        }
        self.copy(ty, from, to)
    }

    fn moved(&mut self, ty: TyId, pointer: Pointer, by: Id) -> Lowering<Pointer> {
        let size = self.shape(ty)?.info.size;
        let at = match pointer.root {
            Root::Nothing => pointer.at,
            Root::Object(..) => self.int(op::I_ADD, Ty::U32, pointer.at, by),
            Root::Given => {
                let size = self.u32(size as u32);
                let by = self.int(op::I_MUL, Ty::U32, by, size);
                self.int(op::I_ADD, Ty::U32, pointer.at, by)
            }
            Root::Memory => {
                let (by, size) = (self.widen(by, true), self.module.number(Ty::U64, size));
                let by = self.int(op::I_MUL, Ty::U64, by, size);
                self.int(op::I_ADD, Ty::U64, pointer.at, by)
            }
        };
        Ok(Pointer { at, ..pointer })
    }

    /// Copies values one after another. When they may overlap, it begins at the end from which none
    /// is written before it is read.
    fn copy_many(&mut self, may_overlap: bool, of: FnRef, args: &[Operand]) -> Lowering<()> {
        let ty = self.named_ty(of)?;
        if self.shape(ty)?.leaves.is_empty() {
            return Ok(());
        }
        let (from, to) = (self.pointer_of(args[0])?, self.pointer_of(args[1])?);
        let (count, _) = self.number_of(args[2])?;
        let turns = match may_overlap && (from.root == to.root) {
            true => {
                let word = if from.root == Root::Memory { Ty::U64 } else { Ty::U32 };
                self.compare_int(op::U_LESS, word, from.at, to.at)
            }
            false => self.module.number(Ty::Bool, 0),
        };
        let (from, to) = (self.behind(from).spot, self.behind(to).spot);
        let one = self.u32(1);
        let last = self.int(op::I_SUB, Ty::U32, count, one);
        if let Spot::Memory { .. } = to {
            self.leave();
        }
        self.quietly(|this| {
            this.repeat_by(count, |this, index| {
                let turned = this.int(op::I_SUB, Ty::U32, last, index);
                let index = this.select(turns, Ty::U32, turned, index);
                let (from, to) = (this.element(ty, from, index)?, this.element(ty, to, index)?);
                this.copy_apart(ty, from, to)
            })
        })
    }

    /// Below 0, 0, or above it, as the first byte that differs is
    fn compare_bytes(&mut self, args: &[Operand]) -> Lowering<Id> {
        let (a, b) = (self.pointed(args[0])?, self.pointed(args[1])?);
        let (count, _) = self.number_of(args[2])?;
        let ty = self.module.ty(Ty::U32);
        let found = self.new_variable(ty);
        let zero = self.u32(0);
        self.store(found, zero);
        self.repeat_by(count, |this, index| {
            let before = this.load(found, Ty::U32);
            let is_same = this.compare_int(op::I_EQUAL, Ty::U32, before, zero);
            this.when(is_same, |this| {
                let (a, b) = (this.byte(a, index)?, this.byte(b, index)?);
                let apart = this.int(op::I_SUB, Ty::U32, a, b);
                this.store(found, apart);
                Ok(())
            })
        })?;
        Ok(self.load(found, Ty::U32))
    }

    // ---------------------------------------------------------------------
    // Atomics

    /// The semantics that an order of `core::atomic` is in SPIR-V
    fn order(&mut self, order: Operand) -> Lowering<u32> {
        use order::{ACQUIRE, ACQUIRE_RELEASE, AVAILABLE, RELEASE, VISIBLE};
        const ALL: u32 = order::MEMORY | order::GROUP_MEMORY;
        let (order, _) = self.number_of(order)?;
        match self.module.known(order) {
            Some(0) => Ok(0),
            Some(2) => Ok(ACQUIRE | ALL | VISIBLE),
            Some(3) => Ok(RELEASE | ALL | AVAILABLE),
            Some(4) => Ok(ACQUIRE_RELEASE | ALL | AVAILABLE | VISIBLE),
            Some(_) => self.wrong("a shader has no `.seq_cst`, for which Vulkan has nothing; use `.acq_rel`"),
            None => self.wrong("the order of an atomic operation in a shader is one that is known at compile time"),
        }
    }

    fn atomic(&mut self, intrinsic: Intrinsic, args: &[Operand], to: PlaceId) -> Lowering<()> {
        let pointer = self.operand_ty(args[0]);
        let Some(ty) = self.pointee(pointer) else { return self.mistake("what a pointer leads to") };
        let at = self.pointed(args[0])?;
        let orders = match intrinsic {
            Intrinsic::AtomicLoad => &args[1..2],
            Intrinsic::AtomicCompareExchange => &args[3..5],
            _ => &args[2..3],
        };
        let order = self.order(orders[0])?;
        let failed = match orders {
            [_, failed] => self.order(*failed)?,
            _ => 0,
        };
        let Some(kind) = self.shape(ty)?.kind().filter(|&kind| kind != Kind::Pointer) else {
            return self.wrong("an atomic in a shader holds an integer of 32 bits");
        };
        let mut given = Vec::with_capacity(2);
        for &arg in &args[1..(args.len() - orders.len())] {
            given.push(self.number_of(arg)?.0);
        }
        let group = match at {
            Spot::Object { id, leaf, at } if self.objects[id.0 as usize].storage == storage::WORKGROUP => {
                Some((id, leaf, at))
            }
            _ => None,
        };
        if group.is_none() && !matches!(at, Spot::Memory { .. }) {
            // No other thread has it.
            let before = self.read_number(kind, at)?;
            let int = if let Kind::Int(int) = kind { int } else { Int::U32 };
            let cut = |this: &mut Self, own: u32, by: Id| {
                let made = this.int(own, int.ty(), before, by);
                this.cut(int, made)
            };
            let after = match intrinsic {
                Intrinsic::AtomicLoad => return self.give(to, before),
                Intrinsic::AtomicStore => return self.write_number(at, kind, given[0]),
                Intrinsic::AtomicSwap => given[0],
                Intrinsic::AtomicCompareExchange => {
                    let is_old = self.compare(Compare::Eq, kind, before, given[0]);
                    let ty = self.ty_of(kind);
                    let after = self.select(is_old, ty, given[1], before);
                    self.write_number(at, kind, after)?;
                    return self.give_two(to, before, is_old);
                }
                Intrinsic::AtomicAdd => cut(self, op::I_ADD, given[0]),
                Intrinsic::AtomicSub => cut(self, op::I_SUB, given[0]),
                Intrinsic::AtomicAnd => cut(self, op::BITWISE_AND, given[0]),
                Intrinsic::AtomicOr => cut(self, op::BITWISE_OR, given[0]),
                _ => cut(self, op::BITWISE_XOR, given[0]),
            };
            self.write_number(at, kind, after)?;
            return self.give(to, before);
        };
        let Kind::Int(int) = kind else {
            return self.wrong("an atomic in a shader holds an integer of 32 bits");
        };
        if int.bytes < 4 {
            return self.wrong("an atomic in a shader holds an integer of 32 bits");
        }
        let own = int.ty();
        if own == Ty::U64 {
            self.module.need(capability::INT_64_ATOMICS);
        }
        if intrinsic != Intrinsic::AtomicLoad {
            self.leave();
        }
        // Others may have written memory before this one, and may write this number at any time.
        self.write_waiting();
        self.remembered.clear();
        let (pointer, scope) = match (at, group) {
            (Spot::Memory { base, offset }, _) => {
                self.writes |= intrinsic != Intrinsic::AtomicLoad;
                (self.address(own, base, offset), scope::QUEUE_FAMILY)
            }
            (_, Some((id, leaf, at))) => (self.leaf_at(id, leaf, at), scope::GROUP),
            _ => return self.mistake("an atomic that is nowhere"),
        };
        let (scope, order) = (self.u32(scope), self.u32(order));
        let made = match intrinsic {
            Intrinsic::AtomicLoad => self.make(op::ATOMIC_LOAD, own, &[pointer, scope, order]),
            Intrinsic::AtomicStore => {
                self.act(op::ATOMIC_STORE, &[pointer.0, scope.0, order.0, given[0].0]);
                return Ok(());
            }
            Intrinsic::AtomicCompareExchange => {
                let failed = self.u32(failed);
                let all = [pointer, scope, order, failed, given[1], given[0]];
                let before = self.make(op::ATOMIC_COMPARE_EXCHANGE, own, &all);
                let is_old = self.compare_int(op::I_EQUAL, own, before, given[0]);
                return self.give_two(to, before, is_old);
            }
            _ => {
                let op = match intrinsic {
                    Intrinsic::AtomicSwap => op::ATOMIC_EXCHANGE,
                    Intrinsic::AtomicAdd => op::ATOMIC_I_ADD,
                    Intrinsic::AtomicSub => op::ATOMIC_I_SUB,
                    Intrinsic::AtomicAnd => op::ATOMIC_AND,
                    Intrinsic::AtomicOr => op::ATOMIC_OR,
                    _ => op::ATOMIC_XOR,
                };
                self.make(op, own, &[pointer, scope, order, given[0]])
            }
        };
        self.give(to, made)
    }

    // ---------------------------------------------------------------------
    // Variables outside the functions

    /// The pointer to the variable that `of`, a call of `core::spirv::variable`, names
    fn outside(&mut self, of: FnRef) -> Lowering<Pointer> {
        let ty = self.named_ty(of)?;
        let args = self.db.types.list(of.args).to_vec();
        let mut values = args.into_iter().filter_map(|arg| match arg {
            Arg::Value(value) => self.db.types.value(value).as_data(),
            _ => None,
        });
        let (Some(name), Some(storage), decorations) = (values.next(), values.next(), values.next()) else {
            return self.mistake("a variable without its name");
        };
        let name = self.db.text_at(name.into());
        let storage = self.db.word_at(storage.into());
        if storage == storage::PUSH_CONSTANT {
            return self.given(ty, &name);
        }
        let mut said = Vec::new();
        if let Some(data) = decorations {
            let ty = self.db.type_of_data(data);
            for (spot, ty) in self.db.elements(data.into(), ty) {
                match self.db.numbered(spot, ty) {
                    Ok(one) => said.push(one),
                    Err(what) => return self.wrong(what),
                }
            }
        }
        let is_group = storage == storage::WORKGROUP;
        if !is_group && !matches!(storage, storage::INPUT | storage::OUTPUT | storage::PRIVATE) {
            return self.wrong(format!("the compiler does not know the storage class {storage} yet"));
        }
        let name: Symbol = self.db.interner.intern(&name);
        let id = self.object(Which::Outside(name, storage), ty, 1)?;
        let shape = self.shape(ty)?;
        if (shape.leaves.len() > 1) && !is_group && (storage != storage::PRIVATE) {
            return self.wrong("a value of the GPU is one number, or one `core::spirv::Vector`");
        }
        if shape.leaves.iter().any(|leaf| leaf.kind == Kind::Pointer) {
            let ty = self.db.show(ty);
            return self.wrong(format!(
                "a `{ty}` has a reference or a pointer in it, which leads nowhere in another phase or thread"
            ));
        }
        let is_zero = is_group && !is_blank(self.db, ty);
        if is_zero && let Some(own) = not_zero(self.db, ty) {
            let own = self.db.show(own);
            return self.wrong(format!(
                "each number that the threads of a group share begins as 0, which may be no value of `{own}`"
            ));
        }
        let is_vector = self.is_vector(ty);
        let object = &mut self.objects[id.0 as usize];
        object.storage = storage;
        object.is_vector = is_vector;
        object.is_zero = is_zero;
        object.decorations = said.into();
        self.outside_of.insert(id, (name, ty));
        let spot = self.start_of(id);
        self.pointer(spot, None)
    }

    /// `core::spirv::wave`
    fn wave(&mut self, of: FnRef, from: Operand, to: PlaceId) -> Lowering<()> {
        /// How the numbers are taken together: all, or those of the threads before this one
        const ALL: u32 = 0;
        const BEFORE: u32 = 2;
        // In the order of `core::spirv::Wave`
        let Some(how @ 0..=3) = self.db.comptime_number(of) else {
            return self.mistake("what a wave makes is not known");
        };
        // What a thread has that is to leave is not counted.
        self.leave();
        let (own, kind) = self.number_of(from)?;
        let (ty, scope) = (self.ty_of(kind), self.u32(scope::WAVE));
        self.module.need(capability::WAVES);
        if let (Kind::Bool, 2 | 3) = (kind, how) {
            self.module.need(capability::WAVE_VOTE);
            let op = if how == 2 { op::WAVE_ALL } else { op::WAVE_ANY };
            let made = self.make(op, Ty::Bool, &[scope, own]);
            return self.give(to, made);
        }
        let [signed, unsigned, float] = match how {
            0 | 1 => [op::WAVE_I_ADD, op::WAVE_I_ADD, op::WAVE_F_ADD],
            2 => [op::WAVE_S_MIN, op::WAVE_U_MIN, op::WAVE_F_MIN],
            _ => [op::WAVE_S_MAX, op::WAVE_U_MAX, op::WAVE_F_MAX],
        };
        let op = match kind {
            Kind::Int(int) if int.signed => signed,
            Kind::Int(_) => unsigned,
            Kind::Float(_) => float,
            _ => return self.wrong("the threads of a wave take numbers together, and this is none"),
        };
        self.module.need(capability::WAVE_ARITHMETIC);
        let (result, made) = (self.module.ty(ty), self.module.id());
        let taken = if how == 1 { BEFORE } else { ALL };
        self.act(op, &[result.0, made.0, scope.0, taken, own.0]);
        let made = match kind {
            Kind::Int(int) => self.cut(int, made),
            _ => made,
        };
        self.give(to, made)
    }

    fn end_by(&mut self, trap: Trap) -> Lowering<()> {
        self.end_with(trap, How::Plain, trap.text().to_string(), Vec::new());
        Ok(())
    }

    /// The text that the operand is a reference to, if it is known
    fn known_text(&mut self, from: Operand) -> Lowering<Option<String>> {
        let pointer = self.pointer_of(from)?;
        let (Root::Object(id, leaf), Some(len)) = (pointer.root, pointer.len) else { return Ok(None) };
        let (Some(at), Some(len)) = (self.module.known(pointer.at), self.module.known(len)) else {
            return Ok(None);
        };
        let Some(values) = &self.objects[id.0 as usize].values else { return Ok(None) };
        let bytes = values[leaf as usize].get((at as usize)..((at + len) as usize));
        let bytes: Option<Vec<u8>> = bytes.map(|bytes| bytes.iter().map(|&byte| byte as u8).collect());
        Ok(bytes.and_then(|bytes| String::from_utf8(bytes).ok()))
    }

    /// `core::trap::report`: a text, a tuple of references to values, and how they go together
    fn report_values(&mut self, args: &[Operand]) -> Lowering<()> {
        if self.checks != Checks::Report {
            return Ok(());
        }
        let text = self.known_text(args[0])?.unwrap_or_default();
        let (how, _) = self.number_of(args[2])?;
        let how = match self.module.known(how) {
            Some(1) => How::Format,
            Some(2) => How::Unequal,
            _ => How::Plain,
        };
        let Some(all) = self.pointee(self.operand_ty(args[1])) else {
            return self.mistake("a report of no values");
        };
        let from = self.pointed(args[1])?;
        let shape = self.shape(all)?;
        let held = self.db.held(all);
        let mut values = Vec::with_capacity(held.len());
        for (index, &ty) in held.iter().enumerate() {
            let from = self.part(&shape, from, index as u32)?;
            values.push(self.reported(ty, from)?);
        }
        self.end_with(Trap::Panic, how, text, values);
        Ok(())
    }

    /// The value at `from` as the three words of a message, or what its references lead to
    fn reported(&mut self, mut ty: TyId, mut from: Spot) -> Lowering<[Id; 3]> {
        while let TyKind::Ref { to, .. } = self.db.types.kind(ty)
            && !matches!(
                self.db.types.kind(to),
                TyKind::Str | TyKind::Slice(_) | TyKind::Any { .. }
            )
        {
            let pointer = self.read_pointer(ty, from)?;
            (ty, from) = (to, self.behind(pointer).spot);
        }
        let zero = self.u32(0);
        let base = self.db.types.base(ty);
        let is_number = matches!(
            self.db.types.kind(base),
            TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Bool | TyKind::Char | TyKind::Float { .. }
        );
        if !is_number {
            return Ok([zero; 3]);
        }
        let kind = self.kind(ty)?;
        let is_char = self.db.types.kind(base) == TyKind::Char;
        let own = match self.db.types.kind(base) {
            // A pattern type has fewer values, and as many bits.
            TyKind::Int { .. } | TyKind::Size { .. } => self.kind(base)?,
            _ => kind,
        };
        let number = self.read_number(kind, from)?;
        let (low, high) = match self.ty_of(kind) {
            Ty::U64 => self.split_words(number),
            Ty::F64 => {
                let bits = self.make(op::BITCAST, Ty::U64, &[number]);
                self.split_words(bits)
            }
            Ty::F32 => (self.make(op::BITCAST, Ty::U32, &[number]), zero),
            Ty::Bool => {
                let one = self.u32(1);
                (self.select(number, Ty::U32, one, zero), zero)
            }
            _ => (number, zero),
        };
        Ok([self.u32(value_word(Shown::of(own, is_char))), low, high])
    }

    fn is_vector(&mut self, ty: TyId) -> bool {
        let TyKind::Named { def, .. } = self.db.types.kind(ty) else { return false };
        (self.db.def(def).package == crate::db::Db::CORE) && (self.db.path(def) == "core::spirv::Vector")
    }

    /// The pointer to what the CPU gives, of which there is one
    fn given(&mut self, ty: TyId, name: &str) -> Lowering<Pointer> {
        self.is_shared(ty)?;
        let zero = self.u32(0);
        let size = self.shape(ty)?.info.size;
        if size == 0 {
            return Ok(Pointer { root: Root::Nothing, at: zero, len: None });
        }
        let name = self.db.interner.intern(name);
        let own = Outside { name, storage: storage::PUSH_CONSTANT, ty, leaf: 0 };
        let id = match self.module.given {
            Some((known, id)) if known == own => id,
            Some(_) => return self.wrong("an entry point has one variable that the CPU gives, and this is another"),
            None => {
                let (_, block) = self.module.block(size.div_ceil(4) as u32);
                let id = self.module.variable(storage::PUSH_CONSTANT, block, None);
                self.module.given = Some((own, id));
                id
            }
        };
        self.interface.push(id);
        Ok(Pointer { root: Root::Given, at: zero, len: None })
    }

    /// Whether the CPU and the GPU have values of the type in the same form
    fn is_shared(&mut self, ty: TyId) -> Lowering<()> {
        match not_shared(self.db, ty) {
            Some((own, why)) => {
                let (all, name) = (self.db.show(ty), self.db.show(own));
                let has = if own == ty { String::new() } else { format!("`{all}` has a `{name}`, and ") };
                self.wrong(format!(
                    "{has}a `{name}` cannot be in memory that the CPU and the GPU share: {why}"
                ))
            }
            None => Ok(()),
        }
    }

    // ---------------------------------------------------------------------
    // What a call gives

    pub(super) fn give(&mut self, to: PlaceId, value: Id) -> Lowering<()> {
        let ty = self.place_ty(to);
        if self.shape(ty)?.leaves.is_empty() {
            return Ok(());
        }
        let kind = self.kind(ty)?;
        let to = self.place(to)?.spot;
        self.write_number(to, kind, value)
    }

    fn give_known(&mut self, to: PlaceId, ty: TyId, value: u64) -> Lowering<()> {
        let kind = self.kind(ty)?;
        let value = self.number(kind, value);
        self.give(to, value)
    }

    fn give_pointer(&mut self, to: PlaceId, pointer: Pointer) -> Lowering<()> {
        let to = self.place(to)?.spot;
        self.write_pointer(to, pointer)
    }

    /// Writes a struct of two numbers.
    fn give_two(&mut self, to: PlaceId, first: Id, second: Id) -> Lowering<()> {
        let ty = self.place_ty(to);
        let shape = self.shape(ty)?;
        let to = self.place(to)?.spot;
        for (index, value) in [first, second].into_iter().enumerate() {
            let kind = self.kind(shape.held[index])?;
            let to = self.part(&shape, to, index as u32)?;
            self.write_number(to, kind, value)?;
        }
        Ok(())
    }

    /// Writes an operand to a place of the type `ty`, which has the same numbers.
    fn put_as(&mut self, from: Operand, ty: TyId, to: Spot) -> Lowering<()> {
        match self.shape(ty)?.kind() {
            Some(kind) if kind != Kind::Pointer => {
                let (value, _) = self.number_of(from)?;
                self.write_number(to, kind, value)
            }
            _ => self.put(ty, from, to),
        }
    }

    /// The first type among the arguments of `of`
    fn named_ty(&mut self, of: FnRef) -> Lowering<TyId> {
        let found = self.db.types.list(of.args).iter().copied().find_map(Arg::as_ty);
        match found {
            Some(ty) => Ok(ty),
            None => self.mistake("a call without a type"),
        }
    }
}
