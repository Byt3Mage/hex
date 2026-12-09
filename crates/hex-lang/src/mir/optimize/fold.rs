//! Rewriting a body with its facts (`facts`), statement by statement:
//!
//! 1. A read of a stable local with a known value, or of a primitive
//!    constant item, becomes that value as a constant operand.
//! 2. A stable local that always equals another is read as that other
//!    local, in operands, in index projections, and as the base of places
//!    behind a dereference.
//! 3. An operation whose operands are all constants is computed:
//!    arithmetic, comparisons, negation, casts, and overflow tests.
//! 4. An overflow test whose operands' ranges cannot overflow is `false`.
//! 5. The length of an array is its type's count.
//! 6. A check whose condition is a constant that passes is deleted.
//! 7. A branch on a constant jumps straight to the block it picks.
//!
//! Each step reads the facts found before the pass, so it needs no
//! order among the statements; the pipeline repeats the pass with new
//! facts while anything changes.

use super::{
    facts::{Facts, array_count, interval},
    scalar::{Num, num_of, type_range},
};
use crate::{
    comptime::arith,
    db::Db,
    mir::{
        body::{Body, Local},
        operand::{Const, Operand},
        place::{Base, Place, Proj},
        stmt::{BinOp, Rvalue, Stmt, Terminator},
        types, visit,
    },
};

/// Rewrites `body` with `facts`, giving whether anything changed.
pub fn run(db: &mut Db, body: &mut Body, facts: &Facts) -> bool {
    let mut changed = false;
    for index in 0..body.blocks.len() {
        let stmts = std::mem::take(&mut body.blocks[index].stmts);
        let spans = std::mem::take(&mut body.blocks[index].spans);
        let mut kept = Vec::with_capacity(stmts.len());
        let mut kept_spans = Vec::with_capacity(spans.len());
        for (mut stmt, span) in stmts.into_iter().zip(spans) {
            changed |= rename(body, facts, &mut stmt);
            changed |= constants(db, body, facts, &mut stmt);
            let before = stmt.clone();
            match fold(db, body, facts, stmt) {
                Some(stmt) => {
                    changed |= stmt != before;
                    kept.push(stmt);
                    kept_spans.push(span);
                }
                None => changed = true,
            }
        }
        body.blocks[index].stmts = kept;
        body.blocks[index].spans = kept_spans;
        let mut term = body.blocks[index]
            .term
            .take()
            .expect("every block of a lowered body is finished");
        changed |= rename_term(body, facts, &mut term);
        changed |= constants_term(db, body, facts, &mut term);
        let (term, jumped) = branch(db, body, facts, term);
        changed |= jumped;
        body.blocks[index].term = Some(term);
    }
    changed
}

/// The local `local` always equals, when it is a stable copy.
fn root(facts: &Facts, local: Local) -> Option<Local> {
    facts.get(local)?.copy_of
}

/// Step 2 on `place`: its base and index locals read as the locals they
/// copy. Gives the new place, if any part changed.
fn renamed(body: &mut Body, facts: &Facts, place: Place) -> Option<Place> {
    let base = match place.base {
        Base::Local(local) => root(facts, local).map(Base::Local),
        Base::Const(_) | Base::AbstractConst(_) => None,
    };
    let projs: Vec<Proj> = body.projs(place).to_vec();
    let mut moved = false;
    let projs: Vec<Proj> = projs
        .into_iter()
        .map(|proj| match proj {
            Proj::Index(local) => match root(facts, local) {
                Some(from) => {
                    moved = true;
                    Proj::Index(from)
                }
                None => proj,
            },
            other => other,
        })
        .collect();
    if base.is_none() && !moved {
        return None;
    }
    Some(body.place(base.unwrap_or(place.base), projs))
}

/// Step 2 on every place `stmt` reads. The local an assignment writes as
/// a whole keeps its name.
fn rename(body: &mut Body, facts: &Facts, stmt: &mut Stmt) -> bool {
    let mut changed = false;
    let mut each = |place: &mut Place, body: &mut Body| {
        if let Some(new) = renamed(body, facts, *place) {
            *place = new;
            changed = true;
        }
    };
    match stmt {
        Stmt::Assign(dest, value) => {
            if dest.as_local().is_none() {
                each(dest, body);
            }
            visit::rvalue(value, &mut |place| each(place, body));
        }
        Stmt::Check { cond, .. } => visit::operand(cond, &mut |place| each(place, body)),
    }
    changed
}

fn rename_term(body: &mut Body, facts: &Facts, term: &mut Terminator) -> bool {
    let mut changed = false;
    visit::term(term, &mut |place| {
        if let Some(new) = renamed(body, facts, *place) {
            *place = new;
            changed = true;
        }
    });
    changed
}

/// Step 1 on `operand`: a known primitive value becomes a constant.
fn constant(db: &mut Db, body: &Body, facts: &Facts, operand: &mut Operand) -> bool {
    if matches!(operand, Operand::Const(_)) {
        return false;
    }
    let Some(bits) = facts.value(db, body, operand) else { return false };
    let Some(ty) = types::operand_ty(db, body, operand) else { return false };
    *operand = Operand::Const(Const::Scalar { ty, bits });
    true
}

/// Step 1 on every operand of `stmt`.
fn constants(db: &mut Db, body: &Body, facts: &Facts, stmt: &mut Stmt) -> bool {
    let mut changed = false;
    match stmt {
        Stmt::Assign(_, value) => each_operand(value, &mut |o| changed |= constant(db, body, facts, o)),
        Stmt::Check { cond, .. } => changed |= constant(db, body, facts, cond),
    }
    changed
}

fn constants_term(db: &mut Db, body: &Body, facts: &Facts, term: &mut Terminator) -> bool {
    match term {
        Terminator::If { cond: o, .. } | Terminator::Switch { value: o, .. } => constant(db, body, facts, o),
        Terminator::Goto(_) | Terminator::Return | Terminator::Trap(_) | Terminator::Unreachable => false,
    }
}

/// Calls `f` on each operand of a primitive operation of `value`: the
/// operations steps 1, 3, and 4 apply to.
fn each_operand(value: &mut Rvalue, f: &mut impl FnMut(&mut Operand)) {
    match value {
        Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(_, o, _) => f(o),
        Rvalue::Binary(_, a, b) | Rvalue::Overflows(_, a, b) => {
            f(a);
            f(b);
        }
        _ => {}
    }
}

/// Steps 3 to 6 on `stmt`: `None` when the statement is deleted.
fn fold(db: &mut Db, body: &Body, facts: &Facts, stmt: Stmt) -> Option<Stmt> {
    let (dest, value) = match stmt {
        Stmt::Check {
            cond: Operand::Const(Const::Scalar { bits, .. }),
            expected,
            ..
        } if (bits == 1) == expected => {
            return None;
        }
        Stmt::Assign(dest, value) => (dest, value),
        other => return Some(other),
    };
    let folded = match &value {
        Rvalue::Binary(op, a, b) => binary(db, body, facts, *op, a, b),
        Rvalue::Overflows(op, a, b) => overflows(db, body, facts, *op, a, b).map(u64::from),
        Rvalue::Unary(op, a) => {
            let num = facts.operand_num(db, body, a)?;
            facts.value(db, body, a).map(|bits| arith::unary(*op, num, bits))
        }
        Rvalue::Cast(cast, a, to) => {
            let (from, to) = (facts.operand_num(db, body, a), num_of(db, *to));
            match (facts.value(db, body, a), from, to) {
                (Some(bits), Some(from), Some(to)) => arith::cast(*cast, from, bits, to),
                _ => None,
            }
        }
        Rvalue::Len(place) => array_count(db, body, place),
        _ => None,
    };
    let Some(bits) = folded else { return Some(Stmt::Assign(dest, value)) };
    let ty = types::place_ty(db, body, &dest)?;
    Some(Stmt::Assign(
        dest,
        Rvalue::Use(Operand::Const(Const::Scalar { ty, bits })),
    ))
}

/// Step 3 on `a op b`: its value when both are known and it does not
/// trap.
fn binary(db: &mut Db, body: &Body, facts: &Facts, op: BinOp, a: &Operand, b: &Operand) -> Option<u64> {
    let (num, rhs) = (facts.operand_num(db, body, a)?, facts.operand_num(db, body, b)?);
    let (x, y) = (facts.value(db, body, a)?, facts.value(db, body, b)?);
    arith::binary(op, num, x, rhs, y)
}

/// Steps 3 and 4 on the overflow test of `a op b`: its answer when both
/// values are known, or `false` when no values in their ranges overflow.
fn overflows(db: &mut Db, body: &Body, facts: &Facts, op: BinOp, a: &Operand, b: &Operand) -> Option<bool> {
    let (num, rhs) = (facts.operand_num(db, body, a)?, facts.operand_num(db, body, b)?);
    if let (Some(x), Some(y)) = (facts.value(db, body, a), facts.value(db, body, b)) {
        return arith::overflows(op, num, x, rhs, y);
    }
    let (x, y) = (facts.range(db, body, a, num)?, facts.range(db, body, b, rhs)?);
    let (min, max) = type_range(num)?;
    let Num::Int { bytes, signed } = num else { return None };
    let safe = match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            let (lo, hi) = interval(op, x, y);
            (min <= lo) && (hi <= max)
        }
        // Only `MIN / -1` overflows.
        BinOp::Div => !signed || (x.0 > min) || (y.1 < -1) || (y.0 > -1),
        // The amount must be below the width.
        BinOp::Shl | BinOp::Shr => (y.0 >= 0) && (y.1 < i128::from(bytes * 8)),
        _ => false,
    };
    safe.then_some(false)
}

/// Step 7 on `term`: a branch on a known value becomes a jump. Gives the
/// terminator and whether it changed.
fn branch(db: &mut Db, body: &Body, facts: &Facts, term: Terminator) -> (Terminator, bool) {
    let target = match &term {
        Terminator::If { cond, then, otherwise } => match facts.value(db, body, cond) {
            Some(1) => Some(*then),
            Some(_) => Some(*otherwise),
            None => None,
        },
        Terminator::Switch { value, cases, otherwise } => facts.value(db, body, value).map(|bits| {
            cases
                .iter()
                .find(|&&(case, _)| case == bits)
                .map_or(*otherwise, |&(_, block)| block)
        }),
        _ => None,
    };
    match target {
        Some(block) => (Terminator::Goto(block), true),
        None => (term, false),
    }
}
