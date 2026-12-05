//! Comparing two values of one type, for `==`, `<`, `Eq::eq` and
//! `Ord::cmp`. Both values are given by reference, as `Eq` and `Ord` take
//! them.
//!
//! - Primitives, plain enums and raw pointers compare with one
//!   instruction. `Ord::cmp` on them gives an `Ordering` from two
//!   comparisons; floats use the IEEE total order there, so `cmp` always
//!   has an answer, while `<` and `==` stay IEEE comparisons.
//! - `?T`, arrays, slices and tuples, which the compiler implements `Eq`
//!   and `Ord` for, call a glue body (see `glue`).
//! - Every other type calls its `Eq` or `Ord` impl.

use super::{
    builder::Builder,
    glue::Glue,
    instance::{Instance, Item},
    operand::{Const, Operand},
    place::{Place, Proj},
    resolve::{self, Resolved},
    stmt::{BinOp, Callee, Rvalue},
};
use crate::{
    db::Db,
    resolve::DefKind,
    sema::{
        items::AdtKind,
        tables::{
            auto::{self, Shape},
            casts::Cast,
            intrinsics::Intrinsic,
        },
        ty::{List, Prim, TyId, TyKind},
    },
};

/// The core `Ordering` type.
pub fn ordering_ty(db: &mut Db) -> TyId {
    let def = db.core_item("Ordering").expect("core declares Ordering");
    db.types.intern(TyKind::Named { def, args: List::EMPTY })
}

/// The `Ordering` variant `name` (`Less`, `Equal` or `Greater`) as a
/// constant.
pub fn ordering(db: &mut Db, name: &str) -> Operand {
    let ty = ordering_ty(db);
    let def = db.core_item("Ordering").expect("core declares Ordering");
    let AdtKind::Enum { variants, .. } = &db.adt(def).kind else { unreachable!("Ordering is an enum") };
    let symbol = db.interner.intern(name);
    let value = variants
        .iter()
        .find(|(variant, _)| *variant == symbol)
        .map(|&(_, value)| value)
        .expect("Ordering has the variant");
    Operand::Const(Const::Scalar { ty, bits: value as u64 })
}

/// Whether `ty` compares with one instruction. A type, held as a value
/// at compile time, is its interned id, so two are equal exactly when they
/// are the same type.
pub fn is_scalar(db: &Db, ty: TyId) -> bool {
    match db.types.kind(ty) {
        TyKind::Prim(prim) => !matches!(prim, Prim::Void | Prim::Never | Prim::Str),
        TyKind::Raw(_) | TyKind::Enum { .. } | TyKind::Type(_) => true,
        TyKind::Named { def, .. } => db.def(def).kind == DefKind::Enum,
        _ => false,
    }
}

/// `a == b` for two references `a` and `b` to values of type `ty`, as a
/// `bool` operand.
pub fn equal(b: &mut Builder, db: &mut Db, ty: TyId, a_ref: Operand, b_ref: Operand) -> Operand {
    let bool_ty = db.types.prim(Prim::Bool);
    if is_scalar(db, ty) {
        let (x, y) = (deref(b, db, a_ref, ty), deref(b, db, b_ref, ty));
        return Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, x, y)));
    }
    let call = match uses_glue(db, ty) {
        true => glue_call(db, Glue::Eq, ty),
        false => {
            let method = resolve::core_method(db, "Eq", "eq");
            match resolve::trait_method(db, method, ty, List::EMPTY, List::EMPTY) {
                Resolved::Fn(id) => Callee::Fn(id),
                Resolved::Intrinsic(which, _) => {
                    let value = Rvalue::Intrinsic(which, Box::new([a_ref, b_ref]));
                    return Operand::Copy(b.temp_of(bool_ty, value));
                }
                Resolved::Builtin => unreachable!("only scalars and shapes have built-in `Eq`"),
            }
        }
    };
    Operand::Copy(b.temp_of(bool_ty, Rvalue::Call(call, Box::new([a_ref, b_ref]))))
}

/// `Ord::cmp(a, b)` for two references to values of type `ty`, as an
/// `Ordering` operand.
pub fn order(b: &mut Builder, db: &mut Db, ty: TyId, a_ref: Operand, b_ref: Operand) -> Operand {
    let ordering = ordering_ty(db);
    if is_scalar(db, ty) {
        let (mut x, mut y) = (deref(b, db, a_ref, ty), deref(b, db, b_ref, ty));
        if let TyKind::Prim(prim @ (Prim::F32 | Prim::F64)) = db.types.kind(ty) {
            x = total_order_key(b, db, prim, x);
            y = total_order_key(b, db, prim, y);
        }
        return order_scalars(b, db, x, y);
    }
    let call = match uses_glue(db, ty) {
        true => glue_call(db, Glue::Cmp, ty),
        false => {
            let method = resolve::core_method(db, "Ord", "cmp");
            match resolve::trait_method(db, method, ty, List::EMPTY, List::EMPTY) {
                Resolved::Fn(id) => Callee::Fn(id),
                Resolved::Intrinsic(which, _) => {
                    let value = Rvalue::Intrinsic(which, Box::new([a_ref, b_ref]));
                    return Operand::Copy(b.temp_of(ordering, value));
                }
                Resolved::Builtin => unreachable!("only scalars and shapes have built-in `Ord`"),
            }
        }
    };
    Operand::Copy(b.temp_of(ordering, Rvalue::Call(call, Box::new([a_ref, b_ref]))))
}

/// `Less`, `Equal` or `Greater` for two scalars of one type, from `<`
/// and `==`.
pub fn order_scalars(b: &mut Builder, db: &mut Db, x: Operand, y: Operand) -> Operand {
    let (bool_ty, ordering_ty) = (db.types.prim(Prim::Bool), ordering_ty(db));
    let result = b.temp(ordering_ty);
    let join = b.body.add_block();
    let less = Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(BinOp::Lt, x.clone(), y.clone())));
    let (_, not_less) = b.branch(less);
    let value = ordering(db, "Less");
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    b.switch_to(not_less);
    let same = Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, x, y)));
    let (_, greater) = b.branch(same);
    let value = ordering(db, "Equal");
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    b.switch_to(greater);
    let value = ordering(db, "Greater");
    b.assign(result, Rvalue::Use(value));
    b.goto(join);
    Operand::Copy(result)
}

/// The value a reference points at, copied.
fn deref(b: &mut Builder, db: &mut Db, reference: Operand, ty: TyId) -> Operand {
    let place = match reference {
        Operand::Copy(place) | Operand::Move(place) => place,
        Operand::Const(constant) => {
            let ref_ty = db.types.intern(TyKind::Ref { mutable: false, to: ty });
            b.temp_of(ref_ty, Rvalue::Use(Operand::Const(constant)))
        }
    };
    Operand::Copy(b.project(place, Proj::Deref))
}

/// A signed integer whose order is the IEEE total order of the float `x`:
/// its bits, with every bit but the sign flipped for negative values.
fn total_order_key(b: &mut Builder, db: &mut Db, prim: Prim, x: Operand) -> Operand {
    let (unsigned, signed, which, top) = match prim {
        Prim::F32 => (Prim::U32, Prim::I32, Intrinsic::F32ToBits, 31),
        _ => (Prim::U64, Prim::I64, Intrinsic::F64ToBits, 63),
    };
    let (unsigned_ty, signed_ty) = (db.types.prim(unsigned), db.types.prim(signed));
    let bits = Operand::Copy(b.temp_of(unsigned_ty, Rvalue::Intrinsic(which, Box::new([x]))));
    let bits = Operand::Copy(b.temp_of(signed_ty, Rvalue::Cast(Cast::IntToInt, bits, signed_ty)));
    // `sign` is all ones for a negative value and zero otherwise.
    let shift = Builder::scalar(db, signed, top);
    let sign = Operand::Copy(b.temp_of(signed_ty, Rvalue::Binary(BinOp::Shr, bits.clone(), shift)));
    let sign = Operand::Copy(b.temp_of(unsigned_ty, Rvalue::Cast(Cast::IntToInt, sign, unsigned_ty)));
    let one = Builder::scalar(db, unsigned, 1);
    let mask = Operand::Copy(b.temp_of(unsigned_ty, Rvalue::Binary(BinOp::Shr, sign, one)));
    let mask = Operand::Copy(b.temp_of(signed_ty, Rvalue::Cast(Cast::IntToInt, mask, signed_ty)));
    Operand::Copy(b.temp_of(signed_ty, Rvalue::Binary(BinOp::BitXor, bits, mask)))
}

fn glue_call(db: &mut Db, glue: Glue, ty: TyId) -> Callee {
    Callee::Fn(
        db.instances
            .intern(Instance { item: Item::Glue(glue, ty), args: List::EMPTY }),
    )
}

/// A shared reference to `place` of type `ty`, in a new temporary.
pub fn borrow(b: &mut Builder, db: &mut Db, place: Place, ty: TyId) -> Operand {
    let ref_ty = db.types.intern(TyKind::Ref { mutable: false, to: ty });
    Operand::Copy(b.temp_of(ref_ty, Rvalue::Ref { mutable: false, place }))
}

/// Whether the compiler implements `Eq` and `Ord` for `ty` through glue.
pub fn uses_glue(db: &Db, ty: TyId) -> bool {
    matches!(
        auto::shape_of(db, ty),
        Some((Shape::Optional | Shape::Array | Shape::Slice | Shape::Tuple, _))
    )
}
