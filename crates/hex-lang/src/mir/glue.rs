//! Glue: bodies the compiler writes itself. `?T`, arrays, slices and
//! tuples implement `Eq` and `Ord` with no impl in `core.hxl` (see
//! `sema/tables/auto.rs`), so the code that compares them is generated
//! here, once per type, as an ordinary instance any call can name.
//!
//! - `?T`: `null` equals `null` and is less than every value; two values
//!   compare as `T`.
//! - `[T; N]` and `[T]`: element by element, then, for slices, by length.
//! - tuples: field by field.
//!
//! # How to add glue
//!
//! Add a variant to `Glue` with its name and signature, and a case in
//! `body` that writes it with a `Builder`.

use super::{
    body::{Body, Local},
    builder::Builder,
    compare::{self, ordering, ordering_ty},
    instance::InstanceId,
    operand::Operand,
    place::{Place, Proj},
    stmt::{BinOp, Rvalue, Terminator},
};
use crate::{
    db::Db,
    sema::{
        tables::auto::{self, Shape},
        ty::{Prim, TyId, TyKind},
    },
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Glue {
    /// `Eq::eq(a: &T, b: &T): bool`.
    Eq,
    /// `Ord::cmp(a: &T, b: &T): Ordering`.
    Cmp,
}

impl Glue {
    pub fn name(self) -> &'static str {
        match self {
            Glue::Eq => "eq",
            Glue::Cmp => "cmp",
        }
    }
}

/// The parameter types and return type of glue for `ty`.
pub fn signature(db: &mut Db, glue: Glue, ty: TyId) -> (Box<[TyId]>, TyId) {
    let reference = db.types.intern(TyKind::Ref { mutable: false, to: ty });
    let ret = match glue {
        Glue::Eq => db.types.prim(Prim::Bool),
        Glue::Cmp => ordering_ty(db),
    };
    (Box::new([reference, reference]), ret)
}

/// The body of the glue instance `id`.
pub fn body(db: &mut Db, id: InstanceId, glue: Glue, ty: TyId) -> Body {
    let (params, ret) = signature(db, glue, ty);
    let mut b = Builder::new(Body::new(id, &params, ret));
    let (a, other) = (Place::local(Local::new(1)), Place::local(Local::new(2)));
    let (a, other) = (a.project(Proj::Deref), other.project(Proj::Deref));
    let (shape, elems) = auto::shape_of(db, ty).expect("glue is made for built-in shapes");
    let result = match shape {
        Shape::Optional => optional(&mut b, db, glue, elems[0], a, other),
        Shape::Array | Shape::Slice => elements(&mut b, db, glue, elems[0], a, other),
        Shape::Tuple => fields(&mut b, db, glue, &elems, a, other),
        Shape::Enum | Shape::Raw => unreachable!("enums and raw pointers compare with one instruction"),
    };
    b.assign(Place::local(Local::RETURN), Rvalue::Use(result));
    b.terminate(Terminator::Return);
    b.finish()
}

/// Compares the elements at `a` and `b` of type `ty`.
fn compare(b: &mut Builder, db: &mut Db, glue: Glue, ty: TyId, a: Place, other: Place) -> Operand {
    let (a, other) = (compare::borrow(b, db, a, ty), compare::borrow(b, db, other, ty));
    match glue {
        Glue::Eq => compare::equal(b, db, ty, a, other),
        Glue::Cmp => compare::order(b, db, ty, a, other),
    }
}

/// The result that means "equal so far": `true`, or `Equal`.
fn same(db: &mut Db, glue: Glue) -> Operand {
    match glue {
        Glue::Eq => Builder::bool(db, true),
        Glue::Cmp => ordering(db, "Equal"),
    }
}

/// Whether a partial result `value` settles the comparison: `false`, or
/// anything but `Equal`.
fn settles(b: &mut Builder, db: &mut Db, glue: Glue, value: Operand) -> Operand {
    let bool_ty = db.types.prim(Prim::Bool);
    let same = same(db, glue);
    Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(BinOp::Ne, value, same)))
}

fn optional(b: &mut Builder, db: &mut Db, glue: Glue, inner: TyId, a: Place, other: Place) -> Operand {
    let bool_ty = db.types.prim(Prim::Bool);
    let result_ty = signature(db, glue, inner).1;
    let result = b.temp(result_ty);
    let join = b.body.add_block();
    let a_present = Operand::Copy(b.temp_of(bool_ty, Rvalue::IsPresent(a.clone())));
    let b_present = Operand::Copy(b.temp_of(bool_ty, Rvalue::IsPresent(other.clone())));
    let (_, a_null) = b.branch(a_present);
    // `a` holds a value.
    let (_, only_a) = b.branch(b_present.clone());
    let value = compare(
        b,
        db,
        glue,
        inner,
        a.project(Proj::Present),
        other.project(Proj::Present),
    );
    b.assign(result.clone(), Rvalue::Use(value));
    b.goto(join);
    b.switch_to(only_a);
    let value = match glue {
        Glue::Eq => Builder::bool(db, false),
        Glue::Cmp => ordering(db, "Greater"),
    };
    b.assign(result.clone(), Rvalue::Use(value));
    b.goto(join);
    // `a` is `null`.
    b.switch_to(a_null);
    let (_, both_null) = b.branch(b_present);
    let value = match glue {
        Glue::Eq => Builder::bool(db, false),
        Glue::Cmp => ordering(db, "Less"),
    };
    b.assign(result.clone(), Rvalue::Use(value));
    b.goto(join);
    b.switch_to(both_null);
    let value = same(db, glue);
    b.assign(result.clone(), Rvalue::Use(value));
    b.goto(join);
    Operand::Copy(result)
}

fn elements(b: &mut Builder, db: &mut Db, glue: Glue, elem: TyId, a: Place, other: Place) -> Operand {
    let (bool_ty, int) = (db.types.prim(Prim::Bool), db.types.prim(Prim::I64));
    let result_ty = signature(db, glue, elem).1;
    let result = b.temp(result_ty);
    let a_len = Operand::Copy(b.temp_of(int, Rvalue::Len(a.clone())));
    let b_len = Operand::Copy(b.temp_of(int, Rvalue::Len(other.clone())));
    // Elements are compared up to the shorter length.
    let shorter = b.temp(int);
    let a_shorter = Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(BinOp::Lt, a_len.clone(), b_len.clone())));
    let (_, b_shorter) = b.branch(a_shorter);
    let after_min = b.body.add_block();
    b.assign(shorter.clone(), Rvalue::Use(a_len.clone()));
    b.goto(after_min);
    b.switch_to(b_shorter);
    b.assign(shorter.clone(), Rvalue::Use(b_len.clone()));
    b.goto(after_min);

    let index = b.temp(int);
    let zero = Builder::int(db, 0);
    b.assign(index.clone(), Rvalue::Use(zero));
    let (head, join) = (b.body.add_block(), b.body.add_block());
    b.goto(head);
    let more = Rvalue::Binary(BinOp::Lt, Operand::Copy(index.clone()), Operand::Copy(shorter));
    let more = Operand::Copy(b.temp_of(bool_ty, more));
    let (_, done) = b.branch(more);
    let at = index.as_local().expect("a temporary is a bare local");
    let value = compare(
        b,
        db,
        glue,
        elem,
        a.project(Proj::Index(at)),
        other.project(Proj::Index(at)),
    );
    let settled = settles(b, db, glue, value.clone());
    let (_, next) = b.branch(settled);
    b.assign(result.clone(), Rvalue::Use(value));
    b.goto(join);
    b.switch_to(next);
    let one = Builder::int(db, 1);
    b.assign(index.clone(), Rvalue::Binary(BinOp::Add, Operand::Copy(index), one));
    b.goto(head);

    // Every compared element was equal: the lengths decide.
    b.switch_to(done);
    let value = match glue {
        Glue::Eq => Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, a_len, b_len))),
        Glue::Cmp => compare::order_scalars(b, db, a_len, b_len),
    };
    b.assign(result.clone(), Rvalue::Use(value));
    b.goto(join);
    Operand::Copy(result)
}

fn fields(b: &mut Builder, db: &mut Db, glue: Glue, field_tys: &[TyId], a: Place, other: Place) -> Operand {
    let result_ty = match glue {
        Glue::Eq => db.types.prim(Prim::Bool),
        Glue::Cmp => ordering_ty(db),
    };
    let result = b.temp(result_ty);
    let join = b.body.add_block();
    for (index, &field) in field_tys.iter().enumerate() {
        let proj = Proj::Field(index as u32);
        let value = compare(b, db, glue, field, a.project(proj), other.project(proj));
        let settled = settles(b, db, glue, value.clone());
        let (_, next) = b.branch(settled);
        b.assign(result.clone(), Rvalue::Use(value));
        b.goto(join);
        b.switch_to(next);
    }
    let value = same(db, glue);
    b.assign(result.clone(), Rvalue::Use(value));
    b.goto(join);
    Operand::Copy(result)
}
