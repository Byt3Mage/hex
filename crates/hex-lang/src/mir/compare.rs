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
//!
//! `<`, `<=`, `>` and `>=` on `?T`, arrays, slices and tuples use `partial`
//! instead of `Ord::cmp` (spec 6.5.3): element by element with the
//! elements' own operators, so floats inside compare by IEEE as they do on
//! their own.
//!
//! Each comparison needs a concrete type, since only then is its
//! implementation known; otherwise it answers `Unresolved` (see
//! `resolve`).

use super::{
    builder::{Builder, Structured},
    glue::{Glue, UNORDERED},
    instance::{Instance, Item},
    operand::{Const, Operand},
    place::{Place, Proj},
    resolve::{self, Resolved, Unresolved},
    stmt::{BinOp, Callee, Rvalue},
};
use crate::{
    db::Db,
    lang::{OpTrait, Order},
    layout::{is_unsized, meta_words},
    resolve::DefKind,
    sema::{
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
    let def = db.lang.ordering.def;
    db.types.intern(TyKind::Named { def, args: List::EMPTY })
}

/// The `Ordering` variant `order` as a constant.
pub fn ordering(db: &mut Db, order: Order) -> Operand {
    let ty = ordering_ty(db);
    let value = db.lang.ordering.value(order);
    Operand::Const(Const::Scalar { ty, bits: value as u64 })
}

/// Whether `ty` compares with one instruction. A type, held as a value
/// at compile time, is its interned id, so two are equal exactly when they
/// are the same type. A raw pointer to an unsized type is several words
/// (`raw_words`), so it is no scalar.
pub fn is_scalar(db: &Db, ty: TyId) -> bool {
    match db.types.kind(ty) {
        TyKind::Prim(prim) => !matches!(prim, Prim::Void | Prim::Never | Prim::Str),
        TyKind::Raw(to) => !is_unsized(db, to),
        TyKind::Enum { .. } | TyKind::Type(_) => true,
        TyKind::Named { def, .. } => db.def(def).kind == DefKind::Enum,
        _ => false,
    }
}

/// `a == b` for two references `a` and `b` to values of type `ty`, as a
/// `bool` operand. `ty` must be concrete.
pub fn equal(b: &mut Builder, db: &mut Db, ty: TyId, a_ref: Operand, b_ref: Operand) -> Result<Operand, Unresolved> {
    let bool_ty = db.types.prim(Prim::Bool);
    if is_scalar(db, ty) {
        let (x, y) = (deref(b, db, a_ref, ty), deref(b, db, b_ref, ty));
        return Ok(Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, x, y))));
    }
    if let Some(words) = raw_words(db, ty) {
        return equal_raw(b, db, ty, words, a_ref, b_ref);
    }
    let call = match uses_glue(db, ty) {
        true => glue_call(db, Glue::Eq, ty)?,
        false => {
            let method = db.lang.operator(OpTrait::Eq).method;
            match resolve::trait_method(db, method, ty, List::EMPTY, List::EMPTY)? {
                Resolved::Fn(id) => Callee::Fn(id),
                Resolved::Intrinsic(which, _) => {
                    let value = Rvalue::Intrinsic(which, Box::new([a_ref, b_ref]));
                    return Ok(Operand::Copy(b.temp_of(bool_ty, value)));
                }
                Resolved::Builtin => return Err(Unresolved::Unknown("only scalars and shapes have built-in `Eq`")),
            }
        }
    };
    Ok(Operand::Copy(
        b.temp_of(bool_ty, Rvalue::Call(call, Box::new([a_ref, b_ref]))),
    ))
}

/// The words of a raw pointer to an unsized type: its address, then the
/// length of a slice or `str` or the vtables of an `any`. `None` for any
/// other type.
pub fn raw_words(db: &Db, ty: TyId) -> Option<u64> {
    let TyKind::Raw(to) = db.types.kind(ty) else { return None };
    is_unsized(db, to).then(|| 1 + (meta_words(db, to) as u64))
}

/// `a == b` for two references to raw pointers of type `ty` with `words`
/// words each: equal when every word is (spec 6.5.3), the metadata as well
/// as the address. Each pointer is read as an array of `u64` words, which
/// has its layout (`bitcast::same_layout`), and the arrays are compared.
fn equal_raw(
    b: &mut Builder,
    db: &mut Db,
    ty: TyId,
    words: u64,
    a_ref: Operand,
    b_ref: Operand,
) -> Result<Operand, Unresolved> {
    let u64_ty = db.types.prim(Prim::U64);
    let count = db.types.constant(i128::from(words));
    let array_ty = db.types.intern(TyKind::Array(u64_ty, count));
    let mut as_words = |b: &mut Builder, reference: Operand| {
        let pointer = deref(b, db, reference, ty);
        let array = b.temp_of(array_ty, Rvalue::Intrinsic(Intrinsic::Bitcast, Box::new([pointer])));
        borrow(b, db, array, array_ty)
    };
    let (x, y) = (as_words(b, a_ref), as_words(b, b_ref));
    // `[u64; words]` is an array of scalars, which glue compares.
    let call = glue_call(db, Glue::Eq, array_ty)?;
    let bool_ty = db.types.prim(Prim::Bool);
    Ok(Operand::Copy(b.temp_of(bool_ty, Rvalue::Call(call, Box::new([x, y])))))
}

/// `Ord::cmp(a, b)` for two references to values of type `ty`, as an
/// `Ordering` operand. `ty` must be concrete.
pub fn order(b: &mut Builder, db: &mut Db, ty: TyId, a_ref: Operand, b_ref: Operand) -> Result<Operand, Unresolved> {
    let ordering = ordering_ty(db);
    if is_scalar(db, ty) {
        let (mut x, mut y) = (deref(b, db, a_ref, ty), deref(b, db, b_ref, ty));
        if let TyKind::Prim(prim @ (Prim::F32 | Prim::F64)) = db.types.kind(ty) {
            x = total_order_key(b, db, prim, x);
            y = total_order_key(b, db, prim, y);
        }
        return Ok(order_scalars(b, db, x, y));
    }
    let call = match uses_glue(db, ty) {
        true => glue_call(db, Glue::Cmp, ty)?,
        false => {
            let method = db.lang.operator(OpTrait::Ord).method;
            match resolve::trait_method(db, method, ty, List::EMPTY, List::EMPTY)? {
                Resolved::Fn(id) => Callee::Fn(id),
                Resolved::Intrinsic(which, _) => {
                    let value = Rvalue::Intrinsic(which, Box::new([a_ref, b_ref]));
                    return Ok(Operand::Copy(b.temp_of(ordering, value)));
                }
                Resolved::Builtin => return Err(Unresolved::Unknown("only scalars and shapes have built-in `Ord`")),
            }
        }
    };
    Ok(Operand::Copy(
        b.temp_of(ordering, Rvalue::Call(call, Box::new([a_ref, b_ref]))),
    ))
}

/// `Less`, `Equal` or `Greater` for two scalars of one type, from `<`
/// and `==`.
pub fn order_scalars(b: &mut Builder, db: &mut Db, x: Operand, y: Operand) -> Operand {
    let ordering_ty = ordering_ty(db);
    let tests = [
        (BinOp::Lt, x.clone(), y.clone(), ordering(db, Order::Less)),
        (BinOp::Eq, x, y, ordering(db, Order::Equal)),
    ];
    let otherwise = ordering(db, Order::Greater);
    first_holding(b, db, ordering_ty, tests, otherwise)
}

/// The value of the first of `tests` that holds, each a comparison of two
/// operands and the value it gives, or `otherwise`, in a new temporary of
/// type `ty`.
fn first_holding(
    b: &mut Builder,
    db: &mut Db,
    ty: TyId,
    tests: impl IntoIterator<Item = (BinOp, Operand, Operand, Operand)>,
    otherwise: Operand,
) -> Operand {
    let bool_ty = db.types.prim(Prim::Bool);
    let result = b.temp(ty);
    b.alternatives(
        tests,
        |b, (op, x, y, value), next| {
            let holds = Operand::Copy(b.temp_of(bool_ty, Rvalue::Binary(op, x, y)));
            b.require(holds, true, next);
            b.assign(result, Rvalue::Use(value));
        },
        |b| b.assign(result, Rvalue::Use(otherwise)),
    );
    Operand::Copy(result)
}

/// The order the comparison operators use, for two references to values
/// of type `ty`, as a `u8` operand: `Ordering`'s value, or `UNORDERED`.
/// Floats compare by IEEE; `?T`, arrays, slices and tuples through glue;
/// every other type through `Ord::cmp`, which always orders. `ty` must be
/// concrete.
pub fn partial(b: &mut Builder, db: &mut Db, ty: TyId, a_ref: Operand, b_ref: Operand) -> Result<Operand, Unresolved> {
    let byte = db.types.prim(Prim::U8);
    if is_scalar(db, ty) {
        let float = matches!(db.types.kind(ty), TyKind::Prim(Prim::F32 | Prim::F64));
        let (x, y) = (deref(b, db, a_ref, ty), deref(b, db, b_ref, ty));
        return Ok(partial_scalars(b, db, x, y, float));
    }
    if uses_glue(db, ty) {
        let call = glue_call(db, Glue::Partial, ty)?;
        return Ok(Operand::Copy(
            b.temp_of(byte, Rvalue::Call(call, Box::new([a_ref, b_ref]))),
        ));
    }
    let order = order(b, db, ty, a_ref, b_ref)?;
    Ok(Operand::Copy(
        b.temp_of(byte, Rvalue::Cast(Cast::EnumToInt, order, byte)),
    ))
}

/// `partial` for two scalars of one type, from `<`, `==` and, for floats,
/// `>`: a float that is none of the three is NaN on one side.
pub fn partial_scalars(b: &mut Builder, db: &mut Db, x: Operand, y: Operand, float: bool) -> Operand {
    let byte = db.types.prim(Prim::U8);
    let mut tests = vec![
        (BinOp::Lt, x.clone(), y.clone(), Builder::scalar(db, Prim::U8, 0)),
        (BinOp::Eq, x.clone(), y.clone(), Builder::scalar(db, Prim::U8, 1)),
    ];
    let otherwise = match float {
        true => {
            tests.push((BinOp::Lt, y, x, Builder::scalar(db, Prim::U8, 2)));
            Builder::scalar(db, Prim::U8, UNORDERED)
        }
        false => Builder::scalar(db, Prim::U8, 2),
    };
    first_holding(b, db, byte, tests, otherwise)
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
    let (unsigned, signed, top) = match prim {
        Prim::F32 => (Prim::U32, Prim::I32, 31),
        _ => (Prim::U64, Prim::I64, 63),
    };
    let (unsigned_ty, signed_ty) = (db.types.prim(unsigned), db.types.prim(signed));
    let bits = Operand::Copy(b.temp_of(unsigned_ty, Rvalue::Intrinsic(Intrinsic::Bitcast, Box::new([x]))));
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

/// A call of the glue body `glue` for `ty`.
fn glue_call(db: &mut Db, glue: Glue, ty: TyId) -> Result<Callee, Unresolved> {
    let instance = Instance::new(db, Item::Glue(glue, ty), List::EMPTY)?;
    Ok(Callee::Fn(db.instances.intern(instance)))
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
