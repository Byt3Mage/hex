//! Visiting the places a statement, an rvalue or a terminator names, so a
//! pass can read or replace each one. A pass that rewrites places, such as
//! `inline`, goes through here, so a new rvalue needs an arm only once.

use super::{
    operand::Operand,
    place::Place,
    stmt::{Callee, Rvalue, Stmt, Terminator},
};

/// Calls `f` on every place `stmt` names: the destination of an
/// assignment first, then the places its rvalue or check reads or
/// borrows.
pub fn stmt(stmt: &mut Stmt, f: &mut impl FnMut(&mut Place)) {
    match stmt {
        Stmt::Assign(dest, value) => {
            f(dest);
            rvalue(value, f);
        }
        Stmt::Check { cond, .. } => operand(cond, f),
    }
}

/// Calls `f` on every place `value` reads or borrows.
pub fn rvalue(value: &mut Rvalue, f: &mut impl FnMut(&mut Place)) {
    match value {
        Rvalue::Use(o)
        | Rvalue::Unary(_, o)
        | Rvalue::Cast(_, o, _)
        | Rvalue::Coerce(_, o, _)
        | Rvalue::Repeat(o, _)
        | Rvalue::Variant { payload: o, .. } => operand(o, f),
        Rvalue::Binary(_, a, b) | Rvalue::Overflows(_, a, b) => {
            operand(a, f);
            operand(b, f);
        }
        Rvalue::Aggregate(_, os) | Rvalue::Intrinsic(_, os) | Rvalue::Abstract(os) => {
            os.iter_mut().for_each(|o| operand(o, f))
        }
        Rvalue::Call(callee, os) => {
            if let Callee::Value(o) | Callee::Dynamic { object: o, .. } = callee {
                operand(o, f);
            }
            os.iter_mut().for_each(|o| operand(o, f));
        }
        Rvalue::SubSlice { place, start, end, .. } => {
            f(place);
            operand(start, f);
            operand(end, f);
        }
        Rvalue::Ref { place, .. } | Rvalue::IsPresent(place) | Rvalue::VariantIndex(place) | Rvalue::Len(place) => {
            f(place)
        }
        Rvalue::Null(_) => {}
    }
}

/// Calls `f` on every place `term` reads.
pub fn term(term: &mut Terminator, f: &mut impl FnMut(&mut Place)) {
    match term {
        Terminator::If { cond: o, .. } | Terminator::Switch { value: o, .. } => operand(o, f),
        Terminator::Goto(_) | Terminator::Return | Terminator::Trap(_) | Terminator::Unreachable => {}
    }
}

/// Calls `f` on the place `o` reads, if it reads one.
pub fn operand(o: &mut Operand, f: &mut impl FnMut(&mut Place)) {
    if let Operand::Copy(place) | Operand::Move(place) = o {
        f(place);
    }
}
