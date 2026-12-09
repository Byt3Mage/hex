//! What is known about each local's value everywhere it is read.
//!
//! Only *stable* locals have facts. A stable local is never borrowed and
//! never written in part, and is assigned as a whole exactly once, or, for
//! an argument, never: every read sees the value of that one assignment.
//! The assignment may run many times, as in a loop, so a fact about it
//! comes only from what holds every time: constants and the facts of other
//! stable locals.
//!
//! A fact is any of:
//!
//! - `value`: the bits of a primitive value, as `Const::Scalar` holds them;
//! - `range`: the lowest and highest value an integer, `bool`, or `char`
//!   may hold, read as its type reads it (signed or not);
//! - `copy_of`: another stable local this one always equals.
//!
//! Facts are found in one walk over the blocks in reverse postorder, where
//! the block that assigns a local comes before every block that reads it.

use super::scalar::{Num, const_bits, num_of, type_range};
use crate::{
    comptime::arith::{self, wide},
    db::Db,
    layout::LayoutKind,
    mir::{
        body::{Body, Local},
        operand::{Const, Operand},
        place::{Base, Place, Proj},
        stmt::{BinOp, Rvalue, Stmt},
        types,
    },
    sema::ty::TyKind,
};

/// What is known about one local.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fact {
    pub stable: bool,
    pub value: Option<u64>,
    pub range: Option<(i128, i128)>,
    pub copy_of: Option<Local>,
}

/// The facts of every local of a body, by index.
pub struct Facts {
    pub locals: Vec<Fact>,
    /// How each local's value is read, for its primitive types.
    pub nums: Vec<Option<Num>>,
}

impl Facts {
    /// The facts of `body`.
    pub fn of(db: &mut Db, body: &Body) -> Facts {
        let nums = body.locals.iter().map(|decl| num_of(db, decl.ty)).collect();
        let mut facts = Facts { locals: stable_locals(body), nums };
        for block in body.reverse_postorder() {
            for stmt in &body.blocks[block.index()].stmts {
                let Stmt::Assign(dest, value) = stmt else { continue };
                let Some(local) = dest.as_local() else { continue };
                if facts.locals[local.index()].stable {
                    let fact = facts.of_rvalue(db, body, local, value);
                    facts.locals[local.index()] = Fact { stable: true, ..fact };
                }
            }
        }
        facts
    }

    /// The fact of the stable local `local`, or `None` for any other.
    pub fn get(&self, local: Local) -> Option<&Fact> {
        self.locals.get(local.index()).filter(|fact| fact.stable)
    }

    /// The bits `operand` always has, if known.
    pub fn value(&self, db: &mut Db, body: &Body, operand: &Operand) -> Option<u64> {
        match operand {
            Operand::Const(Const::Scalar { bits, .. }) => Some(*bits),
            Operand::Const(_) => None,
            Operand::Copy(place) | Operand::Move(place) => match place.base {
                Base::Local(local) if place.proj.is_empty() => self.get(local)?.value,
                Base::Const(id) if place.proj.is_empty() => const_bits(db, body, place, id),
                _ => None,
            },
        }
    }

    /// The range `operand`'s value lies in, read as `num` reads it: what is
    /// known, or else every value of its type.
    pub fn range(&self, db: &mut Db, body: &Body, operand: &Operand, num: Num) -> Option<(i128, i128)> {
        if let Some(bits) = self.value(db, body, operand) {
            let value = wide(bits, num);
            return Some((value, value));
        }
        let known = operand
            .place()
            .and_then(|place| place.as_local())
            .and_then(|local| self.get(local))
            .and_then(|fact| fact.range);
        known.or_else(|| type_range(num))
    }

    /// The fact the assignment `local = value` gives.
    fn of_rvalue(&self, db: &mut Db, body: &Body, local: Local, value: &Rvalue) -> Fact {
        let num = self.nums[local.index()];
        let unknown = Fact::default();
        match value {
            Rvalue::Use(operand) => {
                let copy_of = operand
                    .place()
                    .and_then(|place| place.as_local())
                    .filter(|&from| self.get(from).is_some());
                let root = copy_of.map(|from| self.locals[from.index()].copy_of.unwrap_or(from));
                let (value, range) = match num {
                    Some(num) => (self.value(db, body, operand), self.range(db, body, operand, num)),
                    None => (None, None),
                };
                Fact { stable: true, value, range, copy_of: root }
            }
            Rvalue::Binary(op, a, b) => {
                let (Some(a_num), Some(b_num)) = (self.operand_num(db, body, a), self.operand_num(db, body, b)) else {
                    return unknown;
                };
                let (Some(x), Some(y)) = (self.value(db, body, a), self.value(db, body, b)) else {
                    return Fact {
                        range: self.binary_range(db, body, *op, a, b, a_num),
                        ..unknown
                    };
                };
                let value = arith::binary(*op, a_num, x, b_num, y);
                let range = match (value, num) {
                    (Some(bits), Some(num)) => Some((wide(bits, num), wide(bits, num))),
                    _ => None,
                };
                Fact { value, range, ..unknown }
            }
            Rvalue::Cast(_, operand, _) => {
                let (Some(from), Some(to)) = (self.operand_num(db, body, operand), num) else { return unknown };
                // A value the target type holds as it is keeps its range.
                let range = self
                    .range(db, body, operand, from)
                    .filter(|&(lo, hi)| type_range(to).is_some_and(|(min, max)| (min <= lo) && (hi <= max)))
                    .filter(|_| matches!((from, to), (Num::Int { .. } | Num::Bits { .. }, Num::Int { .. })));
                Fact { range, ..unknown }
            }
            Rvalue::Len(place) => match array_count(db, body, place) {
                Some(count) => Fact {
                    value: Some(count),
                    range: Some((i128::from(count), i128::from(count))),
                    ..unknown
                },
                None => Fact { range: Some((0, i128::from(i64::MAX))), ..unknown },
            },
            _ => unknown,
        }
    }

    /// How `operand`'s value is read, for a primitive type.
    pub fn operand_num(&self, db: &mut Db, body: &Body, operand: &Operand) -> Option<Num> {
        let ty = types::operand_ty(db, body, operand)?;
        num_of(db, ty)
    }

    /// The range of `a op b` when neither value is known: comparisons give
    /// a `bool`, a remainder is smaller than its divisor, a mask bounds
    /// what passes it, and sums, differences, and products are bounded by
    /// their operands' ranges when no value in them wraps.
    fn binary_range(
        &self,
        db: &mut Db,
        body: &Body,
        op: BinOp,
        a: &Operand,
        b: &Operand,
        num: Num,
    ) -> Option<(i128, i128)> {
        if op.is_comparison() {
            return Some((0, 1));
        }
        let (x, y) = (self.range(db, body, a, num)?, self.range(db, body, b, num)?);
        let range = match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => interval(op, x, y),
            // The remainder takes the dividend's sign and is smaller than
            // the divisor in size.
            BinOp::Rem => {
                let size = y.0.abs().max(y.1.abs()) - 1;
                if size < 0 {
                    return None;
                }
                let lo = if x.0 >= 0 { 0 } else { -size };
                let hi = if x.1 <= 0 { 0 } else { size };
                (lo, hi)
            }
            // Anding with a value that is never negative keeps at most its
            // bits.
            BinOp::BitAnd if (y.0 >= 0) => (0, y.1),
            BinOp::BitAnd if (x.0 >= 0) => (0, x.1),
            _ => return None,
        };
        // A result past the type's range wraps, so the range says nothing.
        // Every operation here gives its operands' type.
        let (min, max) = type_range(num)?;
        ((min <= range.0) && (range.1 <= max)).then_some(range)
    }
}

/// The lowest and highest of `x op y` for `x` and `y` in their ranges,
/// without wrapping.
pub fn interval(op: BinOp, x: (i128, i128), y: (i128, i128)) -> (i128, i128) {
    match op {
        BinOp::Add => (x.0 + y.0, x.1 + y.1),
        BinOp::Sub => (x.0 - y.1, x.1 - y.0),
        _ => {
            let corners = [x.0 * y.0, x.0 * y.1, x.1 * y.0, x.1 * y.1];
            let lo = corners.iter().copied().min().unwrap_or(0);
            let hi = corners.iter().copied().max().unwrap_or(0);
            (lo, hi)
        }
    }
}

/// The number of elements of `place` when it is an array, whose length
/// its type fixes.
pub fn array_count(db: &mut Db, body: &Body, place: &Place) -> Option<u64> {
    let ty = types::place_ty(db, body, place)?;
    if !matches!(db.types.kind(ty), TyKind::Array(..)) {
        return None;
    }
    match db.layout(ty).kind {
        LayoutKind::Array { count, .. } => Some(count),
        _ => None,
    }
}

/// Which locals are stable: assigned as a whole once, or never for an
/// argument, and never borrowed or written in part. `_0` is written by
/// the body for its caller and is never stable.
fn stable_locals(body: &Body) -> Vec<Fact> {
    let count = body.locals.len();
    let mut assigned = vec![0u32; count];
    let mut disturbed = vec![false; count];
    // A place that starts at a local and reaches its own storage, not
    // through a dereference.
    let storage = |place: &Place| match place.base {
        Base::Local(local) if !body.projs(*place).contains(&Proj::Deref) => Some(local),
        _ => None,
    };
    for block in &body.blocks {
        for stmt in &block.stmts {
            let Stmt::Assign(dest, value) = stmt else { continue };
            match dest.as_local() {
                Some(local) => assigned[local.index()] += 1,
                None => {
                    if let Some(local) = storage(dest) {
                        disturbed[local.index()] = true;
                    }
                }
            }
            if let Rvalue::Ref { place, .. } | Rvalue::SubSlice { place, .. } = value
                && let Some(local) = storage(place)
            {
                disturbed[local.index()] = true;
            }
        }
    }
    (0..count)
        .map(|index| {
            let once = match index {
                0 => false,
                arg if arg <= body.arg_count => assigned[arg] == 0,
                _ => assigned[index] == 1,
            };
            Fact {
                stable: once && !disturbed[index],
                ..Fact::default()
            }
        })
        .collect()
}
