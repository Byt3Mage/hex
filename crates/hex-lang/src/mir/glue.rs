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
    builder::{Builder, LeavingTerm, Structured, Unfinished},
    compare::{self, ordering, ordering_ty},
    instance::InstanceId,
    operand::Operand,
    place::{Place, Proj},
    resolve::Unresolved,
    stmt::{BinOp, Rvalue},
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
    let mut w = Writer {
        b: Builder::new(Body::new(Lowering::Instance(id), &params, ret)),
        db,
        glue,
    };
    let (a, other) = (Place::local(Local::new(1)), Place::local(Local::new(2)));
    let (a, other) = (w.b.project(a, Proj::Deref), w.b.project(other, Proj::Deref));
    let result = match auto::shape_of(w.db, ty) {
        Some((Shape::Optional, elems)) => w.optional(elems[0], a, other),
        Some((Shape::Array | Shape::Slice, elems)) => w.elements(elems[0], a, other),
        Some((Shape::Tuple, elems)) => w.fields(&elems, a, other),
        // Glue is made only for the shapes that compare through it
        // (`compare::uses_glue`).
        Some((Shape::Enum | Shape::Raw, _)) | None => {
            w.unknown(Unresolved::Unknown("glue is made for a type it does not serve"))
        }
    };
    w.b.assign(Place::local(Local::RETURN), Rvalue::Use(result));
    let Writer { b, db, .. } = w;
    match b.finish(LeavingTerm::Return) {
        Ok(body) => body,
        Err(Unfinished(body)) => {
            let mut body = *body;
            let what = "a glue body left a block unfinished";
            body.broken = Some(db.internal_error(crate::diagnostics::Diagnostic::internal(None, what)));
            body
        }
    }
}

/// What writes a glue body: the builder, the database, and which glue it
/// is.
struct Writer<'a> {
    b: Builder,
    db: &'a mut Db,
    glue: Glue,
}

impl Structured for Writer<'_> {
    fn builder(&mut self) -> &mut Builder {
        &mut self.b
    }
}

impl Writer<'_> {
    /// Compares the elements at `a` and `b` of type `ty`.
    fn compare(&mut self, ty: TyId, a: Place, other: Place) -> Operand {
        let (a, other) = (
            compare::borrow(&mut self.b, self.db, a, ty),
            compare::borrow(&mut self.b, self.db, other, ty),
        );
        let compared = match self.glue {
            Glue::Eq => compare::equal(&mut self.b, self.db, ty, a, other),
            Glue::Cmp => compare::order(&mut self.b, self.db, ty, a, other),
            Glue::Partial => compare::partial(&mut self.b, self.db, ty, a, other),
        };
        match compared {
            Ok(value) => value,
            Err(unresolved) => self.unknown(unresolved),
        }
    }

    /// The result of a comparison glue cannot write: a compiler bug, kept
    /// with the database as an internal error, or an argument's error, so
    /// the body never runs.
    fn unknown(&mut self, unresolved: Unresolved) -> Operand {
        self.b.body.broken = Some(unresolved.report(self.db, None));
        let ty = result_ty(self.db, self.glue);
        self.b.abstract_value(ty)
    }

    /// The result meaning `name` (`Less`, `Equal` or `Greater`).
    fn ordered(&mut self, name: Order) -> Operand {
        match self.glue {
            Glue::Partial => {
                let value = match name {
                    Order::Less => 0,
                    Order::Equal => 1,
                    Order::Greater => 2,
                };
                Builder::scalar(self.db, Prim::U8, value)
            }
            _ => ordering(self.db, name),
        }
    }

    /// The result that means "equal so far": `true`, or `Equal`.
    fn same(&mut self) -> Operand {
        match self.glue {
            Glue::Eq => Builder::bool(self.db, true),
            Glue::Cmp | Glue::Partial => self.ordered(Order::Equal),
        }
    }

    /// The result when one side is less than the other: `false`, or
    /// `order`.
    fn differ(&mut self, order: Order) -> Operand {
        match self.glue {
            Glue::Eq => Builder::bool(self.db, false),
            Glue::Cmp | Glue::Partial => self.ordered(order),
        }
    }

    /// Whether a partial result `value` settles the comparison: `false`, or
    /// anything but `Equal`.
    fn settles(&mut self, value: Operand) -> Operand {
        let bool_ty = self.db.types.prim(Prim::Bool);
        let same = self.same();
        Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(BinOp::Ne, value, same)))
    }

    /// Assigns `value` to `result`.
    fn set(&mut self, result: Place, value: Operand) {
        self.b.assign(result, Rvalue::Use(value));
    }

    fn optional(&mut self, inner: TyId, a: Place, other: Place) -> Operand {
        let bool_ty = self.db.types.prim(Prim::Bool);
        let result_ty = result_ty(self.db, self.glue);
        let result = self.b.temp(result_ty);
        let a_present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(a)));
        let b_present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(other)));
        self.either(
            // `a` holds a value.
            |w, a_null| {
                w.require(a_present, true, a_null);
                w.either(
                    |w, only_a| {
                        w.require(b_present.clone(), true, only_a);
                        let (a_inner, other_inner) = (w.b.project(a, Proj::Present), w.b.project(other, Proj::Present));
                        let value = w.compare(inner, a_inner, other_inner);
                        w.set(result, value);
                    },
                    |w| {
                        let value = w.differ(Order::Greater);
                        w.set(result, value);
                    },
                );
            },
            // `a` is `null`.
            |w| {
                w.either(
                    |w, both_null| {
                        w.require(b_present.clone(), true, both_null);
                        let value = w.differ(Order::Less);
                        w.set(result, value);
                    },
                    |w| {
                        let value = w.same();
                        w.set(result, value);
                    },
                );
            },
        );
        Operand::Copy(result)
    }

    fn elements(&mut self, elem: TyId, a: Place, other: Place) -> Operand {
        let (bool_ty, int) = (self.db.types.prim(Prim::Bool), self.db.types.prim(Prim::I64));
        let result_ty = result_ty(self.db, self.glue);
        let result = self.b.temp(result_ty);
        let a_len = Operand::Copy(self.b.temp_of(int, Rvalue::Len(a)));
        let b_len = Operand::Copy(self.b.temp_of(int, Rvalue::Len(other)));
        // Elements are compared up to the shorter length.
        let shorter = self.b.temp(int);
        let a_shorter = Rvalue::Binary(BinOp::Lt, a_len.clone(), b_len.clone());
        let a_shorter = Operand::Copy(self.b.temp_of(bool_ty, a_shorter));
        self.either(
            |w, b_shorter| {
                w.require(a_shorter, true, b_shorter);
                w.set(shorter, a_len.clone());
            },
            |w| w.set(shorter, b_len.clone()),
        );
        let index = self.b.temp_local(int);
        let zero = Builder::int(self.db, 0);
        self.set(Place::local(index), zero);
        self.forward(|w, settled| {
            w.forward(|w, done| {
                w.repeat(|w, _| {
                    let more = Rvalue::Binary(BinOp::Lt, Operand::Copy(Place::local(index)), Operand::Copy(shorter));
                    let more = Operand::Copy(w.b.temp_of(bool_ty, more));
                    w.require(more, true, done);
                    let (a_elem, other_elem) = (
                        w.b.project(a, Proj::Index(index)),
                        w.b.project(other, Proj::Index(index)),
                    );
                    let value = w.compare(elem, a_elem, other_elem);
                    // An element that compares equal goes on to the next one.
                    let settles = w.settles(value.clone());
                    w.either(
                        |w, next| {
                            w.require(settles, true, next);
                            w.set(result, value);
                            w.b.jump(settled);
                        },
                        |_| {},
                    );
                    let one = Builder::int(w.db, 1);
                    let index = Place::local(index);
                    w.b.assign(index, Rvalue::Binary(BinOp::Add, Operand::Copy(index), one));
                });
            });
            // Every compared element was equal: the lengths decide.
            let value = match w.glue {
                Glue::Eq => Operand::Copy(w.b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, a_len, b_len))),
                Glue::Cmp => compare::order_scalars(&mut w.b, w.db, a_len, b_len),
                Glue::Partial => compare::partial_scalars(&mut w.b, w.db, a_len, b_len, false),
            };
            w.set(result, value);
        });
        Operand::Copy(result)
    }

    fn fields(&mut self, field_tys: &[TyId], a: Place, other: Place) -> Operand {
        let result_ty = result_ty(self.db, self.glue);
        let result = self.b.temp(result_ty);
        self.alternatives(
            field_tys.iter().enumerate(),
            |w, (index, &field), next| {
                let proj = Proj::Field(index as u32);
                let (a_field, other_field) = (w.b.project(a, proj), w.b.project(other, proj));
                let value = w.compare(field, a_field, other_field);
                // A field that compares equal goes on to the next one.
                let settles = w.settles(value.clone());
                w.require(settles, true, next);
                w.set(result, value);
            },
            |w| {
                let value = w.same();
                w.set(result, value);
            },
        );
        Operand::Copy(result)
    }
}
