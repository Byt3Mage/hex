//! Values with no size, or too large a size, found for each instance. A
//! generic parameter may
//! stand for `str`, `[T]` or `any`, which can be held only behind a
//! reference (`sema::sized`); an instance whose arguments make its body
//! hold one by value cannot be lowered, so `instance::check` reports
//! where: a binding, the returned value, or the type given to `@sizeof`
//! or `@alignof`. Types written without parameters were checked where they
//! are written; a local whose type was inferred, as `let x = *s;` gives,
//! is found here too.
//!
//! Every value a body holds or computes, and every type given to `@sizeof`
//! or `@alignof`, must also be smaller than `layout::MAX_SIZE` bytes (spec
//! 12.8). Each type past it is reported once, where the body first meets
//! it. A type only reached through a description is checked when the
//! description is (`reflect::past_limit`).

use super::instance::{self, Instance, Item};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    layout::MAX_SIZE,
    resolve::{DefId, DefKind},
    sema::{
        display,
        errors::SemaErrorKind,
        sized,
        tables::intrinsics::Intrinsic,
        thir::{Callee, TExprKind, TPatKind, Thir},
        ty::{Arg, TyId, TyKind},
    },
    syntax::{ast::ItemKind, span::Span},
};

/// Every place the instance's body would hold a value with no size.
pub fn failures(db: &mut Db, instance: &Instance, typed: &Thir) -> Vec<Diagnostic> {
    let Some(owner) = instance.owner() else { return Vec::new() };
    let subst = instance::subst(db, instance);
    let file = db.def(owner).file;
    // Each place to check: where it is written and its type, before the
    // instance's arguments are filled in.
    let mut values: Vec<(Span, TyId)> = typed
        .pats
        .iter()
        .filter_map(|pat| match pat.kind {
            TPatKind::Bind { local, .. } => Some((pat.span, typed[local].ty)),
            _ => None,
        })
        .collect();
    if let Item::Def(def) = instance.item
        && db.def(def).kind == DefKind::Fn
        && let Some(span) = ret_span(db, def)
    {
        values.push((span, db.fn_sig(def).ret));
    }
    let mut out = Vec::new();
    for (span, ty) in values {
        let ty = subst.ty(db, ty);
        if let Some(part) = sized::unsized_part(db, ty) {
            let kind = match part == ty {
                true => SemaErrorKind::Unsized { ty: display::show(db, ty) },
                false => SemaErrorKind::HoldsUnsized {
                    ty: display::show(db, ty),
                    part: display::show(db, part),
                },
            };
            push(&mut out, Diagnostic::sema(file, span, kind));
        }
    }
    let mut measured_types: Vec<(Span, TyId)> = Vec::new();
    for node in &typed.exprs {
        let callee = match node.kind {
            TExprKind::Call { callee, .. } | TExprKind::Fn(callee) => callee,
            _ => continue,
        };
        let Callee::Intrinsic {
            which: Intrinsic::SizeOf | Intrinsic::AlignOf,
            args,
            ..
        } = callee
        else {
            continue;
        };
        let Some(Arg::Ty(measured)) = db.types.list(args).first().copied() else { continue };
        measured_types.push((node.span, measured));
        let measured = subst.ty(db, measured);
        if sized::unsized_part(db, measured).is_some() {
            let ty = display::show(db, measured);
            push(
                &mut out,
                Diagnostic::sema(file, node.span, SemaErrorKind::NoSize { ty }),
            );
        }
    }
    let held = typed.exprs.iter().map(|node| (node.span, node.ty));
    let bound = typed.pats.iter().map(|pat| (pat.span, pat.ty));
    let mut met = crate::fx::HashSet::default();
    for (span, ty) in held.chain(bound).chain(measured_types) {
        let ty = subst.ty(db, ty);
        if !met.insert(ty)
            || !db.types.is_concrete(ty)
            || sized::unsized_part(db, ty).is_some()
            || has_bad_length(db, ty)
        {
            continue;
        }
        if db.layout(ty).size > MAX_SIZE {
            let ty = display::show(db, ty);
            push(&mut out, Diagnostic::sema(file, span, SemaErrorKind::TooLarge { ty }));
        }
    }
    out
}

/// Whether an array length inside `ty` is not a length, as `[T; N - 1]`
/// gives with `N = 0`. The substitution that made it reports it, at the
/// generic code it comes from (`subst::Apply::misplaced_value`), and such
/// a type has no size to measure.
fn has_bad_length(db: &Db, ty: TyId) -> bool {
    let types = &db.types;
    if let TyKind::Array(_, len) = types.kind(ty)
        && let Some(value) = types.poly(len).as_constant()
        && !crate::sema::values::LENGTH.holds(value)
    {
        return true;
    }
    let mut bad = false;
    types.each_part(types.kind(ty), &mut |part| {
        if let Arg::Ty(part) = part {
            bad = bad || has_bad_length(db, part);
        }
    });
    bad
}

/// Adds `diagnostic` once.
fn push(out: &mut Vec<Diagnostic>, diagnostic: Diagnostic) {
    if !out.contains(&diagnostic) {
        out.push(diagnostic);
    }
}

/// Where the function `def` writes its return type, if it does.
fn ret_span(db: &mut Db, def: DefId) -> Option<Span> {
    let data = db.def(def).clone();
    let parsed = db.file_ast(data.file);
    let ItemKind::Fn(decl) = &parsed.ast[data.item?].kind else { return None };
    Some(parsed.ast[decl.ret?].span)
}
