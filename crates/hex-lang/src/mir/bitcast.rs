//! The check on each `bitcast<T, U>` an instance makes (spec 11.5): `T`
//! and `U` must have the same layout, the same scalars, of the same widths,
//! at the same offsets, so the bytes of one are a value of the other in
//! memory and in registers alike. Only `core` calls `bitcast`, so a
//! failure is a bug in `core`, but it is reported where the call is, for
//! the instance that makes it.

use super::instance::{self, Instance};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    layout::{LayoutKind, OptionalRepr},
    sema::{
        display,
        errors::SemaErrorKind,
        tables::intrinsics::Intrinsic,
        thir::{Callee, TExprKind, Thir},
        ty::{Arg, TyId, TyKind},
    },
};

/// Every `bitcast` in the instance's body between types of different
/// layouts.
pub fn failures(db: &mut Db, instance: &Instance, typed: &Thir) -> Vec<Diagnostic> {
    let Some(owner) = instance.owner() else { return Vec::new() };
    let subst = instance::subst(db, instance);
    let file = db.def(owner).file;
    let mut out = Vec::new();
    for node in &typed.exprs {
        let TExprKind::Call {
            callee: Callee::Intrinsic { which: Intrinsic::Bitcast, args, .. },
            ..
        } = node.kind
        else {
            continue;
        };
        let &[Arg::Ty(from), Arg::Ty(to)] = db.types.list(args) else { continue };
        let (from, to) = (subst.ty(db, from), subst.ty(db, to));
        if !same_layout(db, from, to) {
            let (from, to) = (display::show(db, from), display::show(db, to));
            let diagnostic = Diagnostic::sema(file, node.span, SemaErrorKind::BitcastLayouts { from, to });
            if !out.contains(&diagnostic) {
                out.push(diagnostic);
            }
        }
    }
    out
}

/// Whether `a` and `b` have the same layout: the same size, and the same
/// scalars at the same offsets, with no union or tagged optional in
/// either, and the collector's addresses in the same words, so a value
/// cast either way is traced as it was made.
pub fn same_layout(db: &mut Db, a: TyId, b: TyId) -> bool {
    match (scalars(db, a), scalars(db, b)) {
        (Some(x), Some(y)) => {
            let (a, b) = (db.layout(a), db.layout(b));
            (x == y) && (a.size == b.size) && (a.trace == b.trace)
        }
        _ => false,
    }
}

/// The offset and width in bytes of each scalar of a value of `ty`, in
/// order, or `None` when it holds a union or a tagged optional, whose
/// bytes depend on the variant.
fn scalars(db: &mut Db, ty: TyId) -> Option<Vec<(u64, u64)>> {
    let mut out = Vec::new();
    add(db, ty, 0, &mut out).then_some(out)
}

/// Adds the scalars of `ty`, placed at `at`, to `out`; `false` for a union
/// or a tagged optional.
fn add(db: &mut Db, ty: TyId, at: u64, out: &mut Vec<(u64, u64)>) -> bool {
    crate::stack::deep(|| {
        let layout = db.layout(ty);
        match &layout.kind {
            LayoutKind::Zero => true,
            LayoutKind::Scalar(_) => {
                out.push((at, layout.size));
                true
            }
            // A reference's own bytes, with 0 for `null`.
            // Only an optional has an optional layout (`layout`); anything
            // else has no scalars to match.
            LayoutKind::Optional(OptionalRepr::Null) => match db.types.kind(ty) {
                TyKind::Optional(inner) => add(db, inner, at, out),
                _ => false,
            },
            LayoutKind::Array { elem, stride, count } => {
                let (elem, stride) = (*elem, *stride);
                (0..*count).all(|index| add(db, elem, at + (index * stride), out))
            }
            LayoutKind::Fields(offsets) => match db.fields(ty) {
                Some((fields, _)) => fields
                    .iter()
                    .zip(offsets.iter())
                    .all(|(&field, &offset)| add(db, field, at + offset, out)),
                // A reference to a slice, a `str` or an `any`: 8-byte words.
                None => {
                    out.extend(offsets.iter().map(|&offset| (at + offset, 8)));
                    true
                }
            },
            LayoutKind::Union(_) | LayoutKind::Optional(OptionalRepr::Tagged(_)) => false,
        }
    })
}

#[cfg(test)]
mod tests {
    use super::same_layout;
    use crate::{
        resolve::DefKind,
        sema::{
            test_support::{app, item},
            ty::{List, Prim, TyKind},
        },
    };

    #[test]
    fn layouts_match_scalar_by_scalar() {
        let (mut db, package) =
            app("struct A { a: u8, b: u32 } struct B { a: u32, b: u8 } struct C { x: f32, y: u32 }");
        let mut named = |name: &str| {
            let def = item(&mut db, package, name);
            assert_eq!(db.def(def).kind, DefKind::Struct);
            db.types.intern(TyKind::Named { def, args: List::EMPTY })
        };
        let (a, b, c) = (named("A"), named("B"), named("C"));
        let prim = |db: &mut crate::db::Db, p: Prim| db.types.prim(p);
        let (u8_, u32_, u64_, f32_, char_, i64_) = (
            prim(&mut db, Prim::U8),
            prim(&mut db, Prim::U32),
            prim(&mut db, Prim::U64),
            prim(&mut db, Prim::F32),
            prim(&mut db, Prim::Char),
            prim(&mut db, Prim::I64),
        );
        let str_ = prim(&mut db, Prim::Str);
        let str_ref = db.types.intern(TyKind::Ref { mutable: false, to: str_ });
        let slice = db.types.intern(TyKind::Slice(u8_));
        let bytes = db.types.intern(TyKind::Ref { mutable: false, to: slice });
        let (eight, two) = (db.types.constant(8), db.types.constant(2));
        let eight = db.types.intern(TyKind::Array(u8_, eight));
        let two = db.types.intern(TyKind::Array(u32_, two));
        let optional = db.types.intern(TyKind::Optional(i64_));
        assert!(same_layout(&mut db, f32_, u32_));
        assert!(same_layout(&mut db, char_, u32_));
        assert!(same_layout(&mut db, str_ref, bytes));
        assert!(same_layout(&mut db, c, two));
        assert!(!same_layout(&mut db, eight, u64_));
        assert!(!same_layout(&mut db, a, b));
        assert!(!same_layout(&mut db, optional, optional));
    }
}
