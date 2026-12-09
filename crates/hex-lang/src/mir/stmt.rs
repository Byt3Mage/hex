//! Statements, rvalues and terminators.
//!
//! A statement either assigns an rvalue to a place or checks a condition.
//! Calls are rvalues, not terminators: nothing unwinds, because a trap ends
//! the task and `try` is lowered to a `match`.
//!
//! Integer arithmetic in `Binary` and `Unary` wraps. The language's checked
//! arithmetic is spelled out: `Overflows` tests whether the operation
//! would overflow, and a `Check` traps when it does. `-x` overflows exactly
//! when `0 - x` does, so negation is checked with `Overflows(Sub, 0, x)`.
//! Back ends therefore never need to know which operations trap, and a
//! check whose condition is known at compile time can simply be deleted.

use super::{Trap, operand::Operand, place::Place};
use super::{body::BlockId, instance::InstanceId};
use crate::sema::{coerce::Coercion, tables::casts::Cast, tables::intrinsics::Intrinsic, ty::TyId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Assign(Place, Rvalue),
    /// Traps with `trap` unless `cond` equals `expected`.
    Check {
        cond: Operand,
        expected: bool,
        trap: Trap,
    },
}

/// A binary operation on primitive values. The operand types decide the
/// machine operation: signed or unsigned, integer or float, and width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    /// Integer division rounds towards zero. Dividing by zero is detected
    /// by the VM itself, so it needs no `Check`.
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    /// The right operand may be any integer type.
    Shl,
    /// Arithmetic for signed left operands, logical for unsigned ones.
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl BinOp {
    /// Whether the result is a `bool` rather than the operands' type.
    pub fn is_comparison(self) -> bool {
        matches!(
            self,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        )
    }

    /// Whether the right operand may have a different integer type.
    pub fn is_shift(self) -> bool {
        matches!(self, BinOp::Shl | BinOp::Shr)
    }

    /// Whether `Overflows` applies: the operations whose result can leave
    /// the integer type's range (`Div` only for `MIN / -1`), and shifts,
    /// whose amount can reach the type's width. The remainder of
    /// `MIN % -1` is 0, so `Rem` never overflows.
    pub fn can_overflow(self) -> bool {
        matches!(
            self,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Shl | BinOp::Shr
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    /// Integer negation wraps; float negation flips the sign.
    Neg,
    /// Bitwise not of an integer.
    BitNot,
    /// Logical not of a `bool`.
    Not,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rvalue {
    Use(Operand),
    Binary(BinOp, Operand, Operand),
    /// `true` when the integer operation would overflow.
    Overflows(BinOp, Operand, Operand),
    Unary(UnOp, Operand),
    /// A row of `sema::tables::casts`, converting to the type given.
    Cast(Cast, Operand, TyId),
    /// One of sema's coercions, converting to the type given.
    Coerce(Coercion, Operand, TyId),
    /// `&place` or `&mut place`.
    Ref {
        mutable: bool,
        place: Place,
    },
    /// `&place[start..end]` or its `&mut` form, on an array or a slice.
    /// Lowering checks the range first.
    SubSlice {
        mutable: bool,
        place: Place,
        start: Operand,
        end: Operand,
    },
    /// A struct, a tuple, an array, or a closure value from its captured
    /// values, in field order.
    Aggregate(TyId, Box<[Operand]>),
    /// Variant `index` of the union type `ty`, holding `payload`.
    Variant {
        ty: TyId,
        index: u32,
        payload: Operand,
    },
    /// `[value; count]`.
    Repeat(Operand, u64),
    /// The empty value of the optional type given.
    Null(TyId),
    /// Whether an optional holds a value, as a `bool`.
    IsPresent(Place),
    /// The index of a union's active variant, as a `u32`.
    VariantIndex(Place),
    /// The number of elements of an array or a slice, as an `int`.
    Len(Place),
    Call(Callee, Box<[Operand]>),
    /// An operation of the compiler's own, named by the intrinsic table.
    /// Its result type is the type of the place it is assigned to.
    Intrinsic(Intrinsic, Box<[Operand]>),
    /// A value only an instance knows, such as a call's result or a size,
    /// in a generic body lowered with its own parameters for the move
    /// check (`body::Lowering`). Its operands are read or moved as written;
    /// its value has the type of the place it is assigned to. In any other
    /// body it is left only where an internal error was kept with the
    /// database, so that body never runs: the verifier rejects it there,
    /// and so do the comptime machine and code generation.
    Abstract(Box<[Operand]>),
}

/// What a call calls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Callee {
    /// A function or closure body known at compile time.
    Fn(InstanceId),
    /// A value of `fn` type.
    Value(Operand),
    /// The method in slot `slot` of the vtable `route` reaches from
    /// `object`, a reference to an `any(...)` (see `mir::vtable`). The
    /// arguments after it are the method's other arguments.
    Dynamic {
        route: super::vtable::Route,
        slot: u32,
        object: Operand,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Terminator {
    Goto(BlockId),
    If {
        cond: Operand,
        then: BlockId,
        otherwise: BlockId,
    },
    /// Jumps to the block paired with the value's bits, or to `otherwise`.
    /// The value is an integer, a `bool`, a `char` or an enum; each case
    /// is written as in `Const::Scalar`.
    Switch {
        value: Operand,
        cases: Box<[(u64, BlockId)]>,
        otherwise: BlockId,
    },
    Return,
    /// A trap that always happens once execution gets here.
    Trap(Trap),
    /// Execution never gets here, as after a call that returns `never`.
    Unreachable,
}

impl Rvalue {
    /// Calls `each` on every operand the rvalue reads, the callee's included:
    /// the function value of a `Callee::Value` and the object of a
    /// `Callee::Dynamic`. Every variant is named, so a new one does not
    /// compile until it says what it reads.
    pub fn for_each_operand<'a>(&'a self, mut each: impl FnMut(&'a Operand)) {
        match self {
            Rvalue::Use(o)
            | Rvalue::Unary(_, o)
            | Rvalue::Cast(_, o, _)
            | Rvalue::Coerce(_, o, _)
            | Rvalue::Repeat(o, _)
            | Rvalue::Variant { payload: o, .. } => each(o),
            Rvalue::Binary(_, a, b) | Rvalue::Overflows(_, a, b) => {
                each(a);
                each(b);
            }
            Rvalue::Aggregate(_, os) | Rvalue::Intrinsic(_, os) | Rvalue::Abstract(os) => os.iter().for_each(each),
            Rvalue::Call(callee, os) => {
                match callee {
                    Callee::Value(o) | Callee::Dynamic { object: o, .. } => each(o),
                    Callee::Fn(_) => {}
                }
                os.iter().for_each(each);
            }
            Rvalue::SubSlice { start, end, .. } => {
                each(start);
                each(end);
            }
            Rvalue::Ref { .. } | Rvalue::IsPresent(_) | Rvalue::VariantIndex(_) | Rvalue::Len(_) | Rvalue::Null(_) => {}
        }
    }

    /// The place the rvalue names directly rather than through an
    /// operand: the place borrowed, sliced, tested or measured.
    pub fn named_place(&self) -> Option<&Place> {
        match self {
            Rvalue::Ref { place, .. }
            | Rvalue::SubSlice { place, .. }
            | Rvalue::IsPresent(place)
            | Rvalue::VariantIndex(place)
            | Rvalue::Len(place) => Some(place),
            Rvalue::Use(_)
            | Rvalue::Unary(..)
            | Rvalue::Cast(..)
            | Rvalue::Coerce(..)
            | Rvalue::Repeat(..)
            | Rvalue::Variant { .. }
            | Rvalue::Binary(..)
            | Rvalue::Overflows(..)
            | Rvalue::Aggregate(..)
            | Rvalue::Intrinsic(..)
            | Rvalue::Abstract(_)
            | Rvalue::Call(..)
            | Rvalue::Null(_) => None,
        }
    }
}

impl Stmt {
    /// Runs `each` on every place the statement names: its destination,
    /// the places its operands read, and the place its rvalue names
    /// directly.
    pub fn for_each_place<'a>(&'a self, mut each: impl FnMut(&'a Place)) {
        match self {
            Stmt::Assign(dest, value) => {
                each(dest);
                value.for_each_operand(|operand| {
                    if let Some(place) = operand.place() {
                        each(place);
                    }
                });
                if let Some(place) = value.named_place() {
                    each(place);
                }
            }
            Stmt::Check { cond, .. } => {
                if let Some(place) = cond.place() {
                    each(place);
                }
            }
        }
    }
}

impl Terminator {
    /// The operand the terminator reads, if any.
    pub fn operand(&self) -> Option<&Operand> {
        match self {
            Terminator::If { cond: operand, .. } | Terminator::Switch { value: operand, .. } => Some(operand),
            Terminator::Goto(_) | Terminator::Return | Terminator::Trap(_) | Terminator::Unreachable => None,
        }
    }

    /// The blocks control can go to next, in order: `then` before
    /// `otherwise`, and a switch's cases before its default.
    pub fn successors(&self) -> impl Iterator<Item = BlockId> + '_ {
        let (pair, cases, last): ([Option<BlockId>; 2], &[(u64, BlockId)], Option<BlockId>) = match self {
            Terminator::Goto(target) => ([Some(*target), None], &[], None),
            Terminator::If { then, otherwise, .. } => ([Some(*then), Some(*otherwise)], &[], None),
            Terminator::Switch { cases, otherwise, .. } => ([None, None], cases, Some(*otherwise)),
            Terminator::Return | Terminator::Trap(_) | Terminator::Unreachable => ([None, None], &[], None),
        };
        pair.into_iter()
            .flatten()
            .chain(cases.iter().map(|&(_, target)| target))
            .chain(last)
    }

    /// Replaces every block control can go to next with `map` of it.
    pub fn retarget(&mut self, mut map: impl FnMut(BlockId) -> BlockId) {
        match self {
            Terminator::Goto(target) => *target = map(*target),
            Terminator::If { then, otherwise, .. } => {
                *then = map(*then);
                *otherwise = map(*otherwise);
            }
            Terminator::Switch { cases, otherwise, .. } => {
                for (_, target) in cases.iter_mut() {
                    *target = map(*target);
                }
                *otherwise = map(*otherwise);
            }
            Terminator::Return | Terminator::Trap(_) | Terminator::Unreachable => {}
        }
    }
}
