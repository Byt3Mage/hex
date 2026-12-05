//! Tests for the two kinds of conversion: implicit coercions at places with
//! an expected type, and explicit `as` casts.

use super::{
    coerce::{Coercion, Pointee, coerce},
    display,
    infer::{Infer, Mismatch, VarKind},
    tables::casts::{Cast, cast},
    test_support::probe,
    ty::TyId,
};
use crate::db::Db;

/// Coerces `from` to `to` in a fresh inference context: the coercion, or
/// the mismatch.
fn coerced(db: &mut Db, from: TyId, to: TyId) -> Result<Option<Coercion>, Mismatch> {
    let mut infer = Infer::new();
    coerce(db, &mut infer, from, to).map(|c| c.coercion)
}

/// A shared reference whose pointee changes.
fn shared(pointee: Pointee) -> Option<Coercion> {
    Some(Coercion::Ref { to_shared: false, pointee })
}

#[test]
fn trait_objects_upcast_to_listed_traits_and_supertraits() {
    let (mut db, _, t) = probe(
        "trait A {} trait B is type(A) {} trait C {}
         fn probe(ab: &any(B, C), ba: &any(C, B), b: &any(B), a: &any(A), c: &any(C), bare: &any) {}",
    );
    let [ab, ba, b, a, c, bare] = t[..] else { unreachable!() };
    // The traits of an `any` have one order: these are one type.
    assert_eq!(ab, ba);
    assert_eq!(coerced(&mut db, ab, b), Ok(shared(Pointee::Upcast)));
    assert_eq!(coerced(&mut db, ab, a), Ok(shared(Pointee::Upcast)));
    assert_eq!(coerced(&mut db, b, a), Ok(shared(Pointee::Upcast)));
    assert_eq!(coerced(&mut db, ab, bare), Ok(shared(Pointee::Upcast)));
    // Neither a trait the object does not have, nor a subtrait.
    assert_eq!(coerced(&mut db, b, c), Err(Mismatch));
    assert_eq!(coerced(&mut db, a, b), Err(Mismatch));
    assert_eq!(coerced(&mut db, bare, a), Err(Mismatch));
}

#[test]
fn references_coerce_to_slices_str_and_any() {
    let (mut db, _, t) = probe(
        "fn probe(arr: &[int; 3], arr_mut: &mut [int; 3], slice: &[int], slice_mut: &mut [int],
                  v: &vec(int), v_mut: &mut vec(int), text: &string, text_mut: &mut string,
                  s: &str, eq: &any(Eq), bare: &any, n: &int, n_mut: &mut int, bytes: &[u8]) {}",
    );
    let [
        arr,
        arr_mut,
        slice,
        slice_mut,
        v,
        v_mut,
        text,
        text_mut,
        s,
        eq,
        bare,
        n,
        n_mut,
        bytes,
    ] = t[..]
    else {
        unreachable!()
    };
    assert_eq!(coerced(&mut db, arr, slice), Ok(shared(Pointee::ArrayToSlice)));
    assert_eq!(
        coerced(&mut db, arr_mut, slice),
        Ok(Some(Coercion::Ref { to_shared: true, pointee: Pointee::ArrayToSlice }))
    );
    assert_eq!(
        coerced(&mut db, arr_mut, slice_mut),
        Ok(Some(Coercion::Ref { to_shared: false, pointee: Pointee::ArrayToSlice }))
    );
    assert_eq!(coerced(&mut db, v, slice), Ok(shared(Pointee::VecToSlice)));
    assert_eq!(
        coerced(&mut db, v_mut, slice_mut),
        Ok(Some(Coercion::Ref { to_shared: false, pointee: Pointee::VecToSlice }))
    );
    assert_eq!(coerced(&mut db, text, s), Ok(shared(Pointee::StringToStr)));
    assert_eq!(
        coerced(&mut db, text_mut, s),
        Ok(Some(Coercion::Ref { to_shared: true, pointee: Pointee::StringToStr }))
    );
    assert_eq!(coerced(&mut db, n, eq), Ok(shared(Pointee::ToAny)));
    assert_eq!(coerced(&mut db, eq, bare), Ok(shared(Pointee::Upcast)));
    assert_eq!(
        coerced(&mut db, n_mut, n),
        Ok(Some(Coercion::Ref { to_shared: true, pointee: Pointee::Same }))
    );
    // A shared reference never becomes unique, element types must agree,
    // and `vec(int)` does not implement `Eq`.
    assert_eq!(coerced(&mut db, n, n_mut), Err(Mismatch));
    assert_eq!(coerced(&mut db, arr, bytes), Err(Mismatch));
    assert_eq!(coerced(&mut db, v, eq), Err(Mismatch));
}

#[test]
fn values_coerce_to_optionals_and_from_never() {
    let (mut db, _, t) = probe("fn probe(n: int, opt: ?int, nested: ??int, never: never, f: f32) {}");
    let [n, opt, nested, never, f] = t[..] else { unreachable!() };
    assert_eq!(coerced(&mut db, n, opt), Ok(Some(Coercion::WrapOptional)));
    assert_eq!(coerced(&mut db, opt, opt), Ok(None));
    assert_eq!(coerced(&mut db, opt, nested), Ok(Some(Coercion::WrapOptional)));
    // Only one level is added.
    assert_eq!(coerced(&mut db, n, nested), Err(Mismatch));
    assert_eq!(coerced(&mut db, never, f), Ok(Some(Coercion::Never)));
    // Numbers never convert implicitly.
    assert_eq!(coerced(&mut db, n, f), Err(Mismatch));
}

#[test]
fn generic_parameters_are_wrapped() {
    let (mut db, _, t) = probe("fn probe<T>(x: T, opt: ?T) {}");
    assert_eq!(coerced(&mut db, t[0], t[1]), Ok(Some(Coercion::WrapOptional)));
}

#[test]
fn literals_are_wrapped_but_unknown_types_are_unified() {
    let (mut db, _, t) = probe("fn probe(opt: ?u8) {}");
    let mut infer = Infer::new();
    // An integer literal is certainly not an optional, so it is wrapped,
    // and becomes `u8`.
    let lit = infer.fresh(&mut db.types, VarKind::Int);
    let out = coerce(&mut db, &mut infer, lit, t[0]).unwrap();
    assert_eq!(out.coercion, Some(Coercion::WrapOptional));
    let resolved = infer.resolve(&mut db.types, lit);
    assert_eq!(display::show(&mut db, resolved), "u8");
    // An unknown type may be the optional itself, so it is unified.
    let unknown = infer.fresh(&mut db.types, VarKind::Any);
    let out = coerce(&mut db, &mut infer, unknown, t[0]).unwrap();
    assert_eq!(out.coercion, None);
    assert_eq!(infer.resolve(&mut db.types, unknown), t[0]);
}

#[test]
fn casts_follow_the_table() {
    let (db, _, t) = probe(
        "enum E { A, B }
         fn probe(i: i64, b: u8, f: f32, flag: bool, c: char, e: E, r: &int, p: *raw int, q: *raw u8,
                  s: &str, u: u32) {}",
    );
    let [i, b, f, flag, c, e, r, p, q, s, u] = t[..] else { unreachable!() };
    let op = |from, to| cast(&db, from, to).map(|rule| (rule.cast, rule.needs_unsafe));
    assert_eq!(op(i, i), Some((Cast::Identity, false)));
    assert_eq!(op(i, b), Some((Cast::IntToInt, false)));
    assert_eq!(op(f, i), Some((Cast::FloatToInt, false)));
    assert_eq!(op(i, f), Some((Cast::IntToFloat, false)));
    assert_eq!(op(flag, u), Some((Cast::BoolToInt, false)));
    assert_eq!(op(c, u), Some((Cast::CharToInt, false)));
    assert_eq!(op(b, c), Some((Cast::ByteToChar, false)));
    assert_eq!(op(e, b), Some((Cast::EnumToInt, false)));
    assert_eq!(op(r, p), Some((Cast::RefToRaw, true)));
    assert_eq!(op(p, q), Some((Cast::RawToRaw, true)));
    // Left out on purpose.
    assert_eq!(op(u, c), None);
    assert_eq!(op(i, e), None);
    assert_eq!(op(p, i), None);
    assert_eq!(op(r, q), None);
    assert_eq!(op(s, i), None);
    assert_eq!(op(i, flag), None);
}
