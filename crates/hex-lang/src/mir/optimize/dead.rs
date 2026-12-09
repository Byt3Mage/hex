//! Removing assignments nothing reads: an assignment to a local that is
//! read nowhere in the body, by an rvalue with no effect, is deleted.
//! Deleting one can leave the locals it read unread, so it repeats until
//! nothing more goes.
//!
//! A local is read when a place names it other than as the whole
//! destination of an assignment: as an operand, behind a dereference, in
//! an index, or as a destination written in part. `_0` is read by the
//! caller.
//!
//! An rvalue has an effect when it calls, runs an intrinsic, divides
//! integers by a value that may be zero, or reads through a raw pointer,
//! which can reach past the program's memory: each of those may trap.
//! Everything else only computes a value.

use crate::{
    bits::Bits,
    db::Db,
    mir::{
        body::{Body, Local},
        operand::{Const, Operand},
        place::{Base, Place, Proj},
        stmt::{BinOp, Rvalue, Stmt},
        types, visit,
    },
    sema::ty::TyKind,
};

/// Deletes the assignments nothing reads, giving whether any went.
pub fn run(db: &mut Db, body: &mut Body) -> bool {
    let mut changed = false;
    loop {
        let read = read_locals(body);
        let mut removed = false;
        for index in 0..body.blocks.len() {
            let mut keep = Vec::with_capacity(body.blocks[index].stmts.len());
            for stmt in &body.blocks[index].stmts {
                let unread = match stmt {
                    Stmt::Assign(dest, value) => {
                        dest.as_local().is_some_and(|local| !read.has(local.index())) && pure(db, body, value)
                    }
                    Stmt::Check { .. } => false,
                };
                keep.push(!unread);
                removed |= unread;
            }
            let block = &mut body.blocks[index];
            let stmts = std::mem::take(&mut block.stmts);
            let spans = std::mem::take(&mut block.spans);
            (block.stmts, block.spans) = stmts
                .into_iter()
                .zip(spans)
                .zip(&keep)
                .filter_map(|(pair, &kept)| kept.then_some(pair))
                .unzip();
        }
        if !removed {
            return changed;
        }
        changed = true;
    }
}

/// The locals some place in `body` reads.
fn read_locals(body: &mut Body) -> Bits {
    let mut read = Bits::new(body.locals.len());
    read.set(Local::RETURN.index());
    let Body { blocks, projs, .. } = body;
    let mut mark = |place: &mut Place| {
        if let Base::Local(local) = place.base {
            read.set(local.index());
        }
        let (start, len) = place.proj.parts();
        for proj in projs.get(start, len) {
            if let Proj::Index(local) = proj {
                read.set(local.index());
            }
        }
    };
    for block in blocks.iter_mut() {
        for stmt in &mut block.stmts {
            match stmt {
                Stmt::Assign(dest, value) => {
                    if dest.as_local().is_none() {
                        mark(dest);
                    }
                    visit::rvalue(value, &mut mark);
                }
                Stmt::Check { cond, .. } => visit::operand(cond, &mut mark),
            }
        }
        visit::term(&mut block.term, &mut mark);
    }
    read
}

/// Whether computing `value` does nothing but give the value.
fn pure(db: &mut Db, body: &Body, value: &Rvalue) -> bool {
    let effect = match value {
        Rvalue::Call(..) | Rvalue::Intrinsic(..) => true,
        // An integer division traps on zero; a constant divisor that is
        // not zero cannot. A float one never traps, but the operand types
        // are not known here, so only constant divisors count.
        Rvalue::Binary(BinOp::Div | BinOp::Rem, _, b) => {
            !matches!(b, Operand::Const(Const::Scalar { bits, .. }) if *bits != 0)
        }
        // Every other operation gives its value and nothing else: the
        // overflow and bounds checks the language asks for are statements of
        // their own, which stay. Every variant is named, so a new one does
        // not compile until it says whether it has an effect.
        Rvalue::Binary(..)
        | Rvalue::Use(_)
        | Rvalue::Overflows(..)
        | Rvalue::Unary(..)
        | Rvalue::Cast(..)
        | Rvalue::Coerce(..)
        | Rvalue::Ref { .. }
        | Rvalue::SubSlice { .. }
        | Rvalue::Aggregate(..)
        | Rvalue::Variant { .. }
        | Rvalue::Repeat(..)
        | Rvalue::Null(_)
        | Rvalue::IsPresent(_)
        | Rvalue::VariantIndex(_)
        | Rvalue::Len(_)
        | Rvalue::Abstract(_) => false,
    };
    if effect {
        return false;
    }
    let mut raw = false;
    let mut value = value.clone();
    visit::rvalue(&mut value, &mut |place| raw |= through_raw(db, body, place));
    !raw
}

/// Whether `place` dereferences a raw pointer on its way.
fn through_raw(db: &mut Db, body: &Body, place: &Place) -> bool {
    let Some(mut ty) = types::base_ty(db, body, place.base) else { return true };
    for &proj in body.projs(*place) {
        if (proj == Proj::Deref) && matches!(db.types.kind(ty), TyKind::Raw(_)) {
            return true;
        }
        let Some(next) = types::project(db, ty, proj) else { return true };
        ty = next;
    }
    false
}
