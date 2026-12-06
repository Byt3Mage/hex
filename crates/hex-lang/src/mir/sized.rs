//! Values with no size, found for each instance. A generic parameter may
//! stand for `str`, `[T]` or `any`, which can be held only behind a
//! reference (`sema::sized`); an instance whose arguments make its body
//! hold one by value cannot be lowered, so `instance::check` reports
//! where: a binding, the returned value, or the type given to `@sizeof`
//! or `@alignof`. Types written without parameters were checked where they
//! are written; a local whose type was inferred, as `let x = *s;` gives,
//! is found here too.

use super::instance::{self, Instance, Item};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind},
    sema::{
        display,
        errors::SemaErrorKind,
        sized,
        tables::intrinsics::Intrinsic,
        thir::{Callee, TExprKind, TPatKind, Thir},
        ty::{Arg, TyId},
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
    for node in &typed.exprs {
        let callee = match node.kind {
            TExprKind::Call { callee, .. } | TExprKind::Fn(callee) => callee,
            _ => continue,
        };
        let Callee::Intrinsic {
            which: Intrinsic::SizeOf | Intrinsic::AlignOf,
            args,
        } = callee
        else {
            continue;
        };
        let Some(Arg::Ty(measured)) = db.types.list(args).first().copied() else { continue };
        let measured = subst.ty(db, measured);
        if sized::unsized_part(db, measured).is_some() {
            let ty = display::show(db, measured);
            push(
                &mut out,
                Diagnostic::sema(file, node.span, SemaErrorKind::NoSize { ty }),
            );
        }
    }
    out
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
