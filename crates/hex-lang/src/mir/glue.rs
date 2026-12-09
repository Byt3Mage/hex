//! Glue: bodies the compiler writes itself. `?T`, arrays, slices and
//! tuples implement `Eq` and `Ord` with no impl in `core` (see
//! `sema/tables/auto.rs`), so the code that compares them is generated
//! here, once per type, as an ordinary instance any call can name.
//!
//! - `?T`: `null` equals `null` and is less than every value; two values
//!   compare as `T`.
//! - `[T; N]` and `[T]`: element by element, then, for slices, by length.
//! - tuples: field by field.
//!
//! `partial` is the order `<`, `<=`, `>` and `>=` use on these types (spec
//! 6.5.3): the same walk as `cmp`, but floats inside compare by IEEE, so a
//! NaN leaves the two values unordered. It gives `Ordering`'s values as a
//! `u8` (`Less` 0, `Equal` 1, `Greater` 2), or `UNORDERED`.
//!
//! # How to add glue
//!
//! Add a variant to `Glue` with its name and signature, and a case in
//! `body` that writes it with a `Builder`.

use super::{
    body::{Body, Local, Lowering},
    builder::Builder,
    compare::{self, ordering, ordering_ty},
    instance::InstanceId,
    operand::Operand,
    place::{Place, Proj},
    resolve::Unresolved,
    stmt::{BinOp, Rvalue, Terminator},
};
use crate::{
    db::Db,
    lang::Order,
    sema::{
        tables::auto::{self, Shape},
        ty::{Prim, TyId, TyKind},
    },
};

/// The `partial` result for two values with no order between them.
pub const UNORDERED: u64 = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Glue {
    /// `Eq::eq(a: &T, b: &T): bool`.
    Eq,
    /// `Ord::cmp(a: &T, b: &T): Ordering`.
    Cmp,
    /// `partial(a: &T, b: &T): u8`: the order the comparison operators use.
    Partial,
}

impl Glue {
    pub fn name(self) -> &'static str {
        match self {
            Glue::Eq => "eq",
            Glue::Cmp => "cmp",
            Glue::Partial => "partial",
        }
    }
}

/// The parameter types and return type of glue for `ty`.
pub fn signature(db: &mut Db, glue: Glue, ty: TyId) -> (Box<[TyId]>, TyId) {
    let reference = db.types.intern(TyKind::Ref { mutable: false, to: ty });
    (Box::new([reference, reference]), result_ty(db, glue))
}

/// The type glue `glue` gives, whatever it compares.
fn result_ty(db: &mut Db, glue: Glue) -> TyId {
    match glue {
        Glue::Eq => db.types.prim(Prim::Bool),
        Glue::Cmp => ordering_ty(db),
        Glue::Partial => db.types.prim(Prim::U8),
    }
}

/// The body of the glue instance `id`.
pub fn body(db: &mut Db, id: InstanceId, glue: Glue, ty: TyId) -> Body {
    let (params, ret) = signature(db, glue, ty);
    let mut b = Builder::new(Body::new(Lowering::Instance(id), &params, ret));
    let (a, other) = (Place::local(Local::new(1)), Place::local(Local::new(2)));
    let (a, other) = (b.project(a, Proj::Deref), b.project(other, Proj::Deref));
    let result = match auto::shape_of(db, ty) {
        Some((Shape::Optional, elems)) => optional(&mut b, db, glue, elems[0], a, other),
        Some((Shape::Array | Shape::Slice, elems)) => elements(&mut b, db, glue, elems[0], a, other),
        Some((Shape::Tuple, elems)) => fields(&mut b, db, glue, &elems, a, other),
        // Glue is made only for the shapes that compare through it.
        Some((Shape::Enum | Shape::Raw, _)) | None => unknown(
            &mut b,
            db,
            glue,
            Unresolved::Unknown("glue is made for a type it does not serve"),
        ),
    };
    b.assign(Place::local(Local::RETURN), Rvalue::Use(result));
    b.terminate(Terminator::Return);
    b.finish()
}

/// Compares the elements at `a` and `b` of type `ty`.
fn compare(b: &mut Builder, db: &mut Db, glue: Glue, ty: TyId, a: Place, other: Place) -> Operand {
    let (a, other) = (compare::borrow(b, db, a, ty), compare::borrow(b, db, other, ty));
    let compared = match glue {
        Glue::Eq => compare::equal(b, db, ty, a, other),
        Glue::Cmp => compare::order(b, db, ty, a, other),
        Glue::Partial => compare::partial(b, db, ty, a, other),
    };
    match compared {
        Ok(value) => value,
        Err(unresolved) => unknown(b, db, glue, unresolved),
    }
}

/// The result of a comparison glue cannot write: a compiler bug, kept
/// with the database as an internal error, or an argument's error, so the
/// body never runs.
fn unknown(b: &mut Builder, db: &mut Db, glue: Glue, unresolved: Unresolved) -> Operand {
    b.body.broken = Some(unresolved.report(db, None));
    let ty = result_ty(db, glue);
    b.abstract_value(ty)
}

/// The result meaning `name` (`Less`, `Equal` or `Greater`).
fn ordered(db: &mut Db, glue: Glue, name: Order) -> Operand {
    match glue {
        Glue::Partial => {
            let value = match name {
                Order::Less => 0,
                Order::Equal => 1,
                Order::Greater => 2,
            };
            Builder::scalar(db, Prim::U8, value)
        }
        _ => ordering(db, name),
    }
}

/// The result that means "equal so far": `true`, or `Equal`.
fn same(db: &mut Db, glue: Glue) -> Operand {
    match glue {
        Glue::Eq => Builder::bool(db, true),
        Glue::Cmp | Glue::Partial => ordered(db, glue, Order::Equal),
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
    let result_ty = result_ty(db, glue);
    let result = b.temp(result_ty);
    let join = b.body.add_block();
    let a_present = Operand::Copy(b.temp_of(bool_ty, Rvalue::IsPresent(a)));
    let b_present = Operand::Copy(b.temp_of(bool_ty, Rvalue::IsPresent(other)));
    let (_, a_null) = b.branch(a_present);
    // `a` holds a value.
    let (_, only_a) = b.branch(b_present.clone());
    let (a_inner, other_inner) = (b.project(a, Proj::Present), b.project(other, Proj::Present));
    let value = compare(b, db, glue, inner, a_inner, other_inner);
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    b.switch_to(only_a);
    let value = match glue {
        Glue::Eq => Builder::bool(db, false),
        Glue::Cmp | Glue::Partial => ordered(db, glue, Order::Greater),
    };
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    // `a` is `null`.
    b.switch_to(a_null);
    let (_, both_null) = b.branch(b_present);
    let value = match glue {
        Glue::Eq => Builder::bool(db, false),
        Glue::Cmp | Glue::Partial => ordered(db, glue, Order::Less),
    };
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    b.switch_to(both_null);
    let value = same(db, glue);
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    Operand::Copy(result)
}

fn elements(b: &mut Builder, db: &mut Db, glue: Glue, elem: TyId, a: Place, other: Place) -> Operand {
    let (bool_ty, int) = (db.types.prim(Prim::Bool), db.types.prim(Prim::I64));
    let result_ty = result_ty(db, glue);
    let result = b.temp(result_ty);
    let a_len = Operand::Copy(b.temp_of(int, Rvalue::Len(a)));
    let b_len = Operand::Copy(b.temp_of(int, Rvalue::Len(other)));
    // Elements are compared up to the shorter length.
    let shorter = b.temp(int);
    let a_shorter = Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(BinOp::Lt, a_len.clone(), b_len.clone())));
    let (_, b_shorter) = b.branch(a_shorter);
    let after_min = b.body.add_block();
    b.assign(shorter, Rvalue::Use(a_len.clone()));
    b.goto(after_min);
    b.switch_to(b_shorter);
    b.assign(shorter, Rvalue::Use(b_len.clone()));
    b.goto(after_min);

    let index = b.temp(int);
    let zero = Builder::int(db, 0);
    b.assign(index, Rvalue::Use(zero));
    let (head, join) = (b.body.add_block(), b.body.add_block());
    b.goto(head);
    let more = Rvalue::Binary(BinOp::Lt, Operand::Copy(index), Operand::Copy(shorter));
    let more = Operand::Copy(b.temp_of(bool_ty, more));
    let (_, done) = b.branch(more);
    let at = index.as_local().expect("a temporary is a bare local");
    let (a_elem, other_elem) = (b.project(a, Proj::Index(at)), b.project(other, Proj::Index(at)));
    let value = compare(b, db, glue, elem, a_elem, other_elem);
    let settled = settles(b, db, glue, value.clone());
    let (_, next) = b.branch(settled);
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    b.switch_to(next);
    let one = Builder::int(db, 1);
    b.assign(index, Rvalue::Binary(BinOp::Add, Operand::Copy(index), one));
    b.goto(head);

    // Every compared element was equal: the lengths decide.
    b.switch_to(done);
    let value = match glue {
        Glue::Eq => Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, a_len, b_len))),
        Glue::Cmp => compare::order_scalars(b, db, a_len, b_len),
        Glue::Partial => compare::partial_scalars(b, db, a_len, b_len, false),
    };
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    Operand::Copy(result)
}

fn fields(b: &mut Builder, db: &mut Db, glue: Glue, field_tys: &[TyId], a: Place, other: Place) -> Operand {
    let result_ty = result_ty(db, glue);
    let result = b.temp(result_ty);
    let join = b.body.add_block();
    for (index, &field) in field_tys.iter().enumerate() {
        let proj = Proj::Field(index as u32);
        let (a_field, other_field) = (b.project(a, proj), b.project(other, proj));
        let value = compare(b, db, glue, field, a_field, other_field);
        let settled = settles(b, db, glue, value.clone());
        let (_, next) = b.branch(settled);
        b.assign(result, Rvalue::Use(value));
        b.goto(join);
        b.switch_to(next);
    }
    let value = same(db, glue);
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    Operand::Copy(result)
}
