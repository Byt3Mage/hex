//! `where` predicates. A predicate is a `bool` expression computed at
//! compile time for each set of arguments a function, struct, union, impl
//! or trait is used with, and every predicate must be `true`. It is only a
//! check: it never tells a generic body anything about its parameters, and
//! inference never looks through it. Bounds belong in `T: type(...)`.
//!
//! A predicate is checked like any expression computed on its own, once,
//! at the definition (`diagnostics`), and computed wherever its arguments
//! become concrete (`check`):
//!
//! - a call or function value whose arguments are concrete once its body
//!   is checked, by the checker;
//! - an instance whose arguments become concrete through the instance
//!   that uses it, by monomorphization;
//! - a struct or union type written with concrete arguments, by type
//!   lowering, or made concrete by a substitution;
//! - a function declared in an impl or trait checks the impl's or trait's
//!   predicates as well, with their part of its arguments.

use super::{
    display,
    errors::SemaErrorKind,
    items,
    ty::{Arg, List, TyId},
};
use crate::{
    comptime::ConstError,
    db::Db,
    diagnostics::Diagnostic,
    mir::instance::{ComptimeExpr, EnvId, Instance, Item},
    resolve::DefId,
    sema::ty::Prim,
    source::FileId,
    syntax::{ast::ExprId, span::Span},
};

/// The predicate `pred` of `def`, as an expression computed on its own.
pub fn key(db: &mut Db, def: DefId, pred: ExprId) -> ComptimeExpr {
    let bool_ty: TyId = db.types.prim(Prim::Bool);
    ComptimeExpr {
        owner: def,
        expr: pred,
        ty: Some(bool_ty),
        env: EnvId::EMPTY,
    }
}

/// The errors of checking the predicates of `def`, reported at the
/// definition.
pub fn diagnostics(db: &mut Db, def: DefId) -> Vec<Diagnostic> {
    let preds = db.generics(def).preds.clone();
    let mut out = Vec::new();
    for pred in preds.iter().copied() {
        let key = key(db, def, pred);
        out.extend(db.typed_comptime(key).diagnostics.iter().cloned());
    }
    out
}

/// Computes the predicates of `def`, and of the impl or trait it is
/// declared in, for `args`, the arguments of an instance of `def` in
/// instance order (see `mir::instance`). Gives the first failure: a
/// predicate that is `false`, reported at `at` when given and at the
/// predicate otherwise, or the error of computing one. Nothing is
/// computed while an argument still depends on a generic parameter, nor
/// for a predicate with errors of its own, which are reported at the
/// definition.
pub fn check(db: &mut Db, def: DefId, args: List<Arg>, at: Option<(FileId, Span)>) -> Option<Diagnostic> {
    let generic = db.types.list(args).iter().any(|&arg| match arg {
        Arg::Ty(ty) => db.types.mentions_params(ty),
        Arg::Value(value) => db.types.poly(value).mentions(&|_| true),
    });
    if generic {
        return None;
    }
    if let Some(parent) = items::generic_parent(db, def) {
        // A trait's `Self` follows its own parameters, and is not one of
        // the arguments its predicates are computed with.
        let count = items::instance_params(db, parent).len().min(args.len());
        let parent_args = db.types.sub_list(args, 0..count);
        if let Some(failed) = check_own(db, parent, parent_args, at) {
            return Some(failed);
        }
    }
    check_own(db, def, args, at)
}

/// `check` for the predicates `def` declares itself.
fn check_own(db: &mut Db, def: DefId, args: List<Arg>, at: Option<(FileId, Span)>) -> Option<Diagnostic> {
    let preds = db.generics(def).preds.clone();
    if preds.is_empty() || (items::instance_params(db, def).len() != args.len()) {
        return None;
    }
    for pred in preds.iter().copied() {
        let key = key(db, def, pred);
        if !db.typed_comptime(key).diagnostics.is_empty() {
            continue;
        }
        let id = db.instances.intern(Instance { item: Item::Comptime(key), args });
        match db.const_eval(id).as_ref() {
            Ok(value) if value.objects[0].bytes[0] != 0 => {}
            Ok(_) => {
                let file = db.def(def).file;
                let span = db.file_ast(file).ast[pred].span;
                let predicate = db.sources.get(file).text[span.range()].to_string();
                let values = values(db, def, args);
                let (file, span) = at.unwrap_or((file, span));
                return Some(Diagnostic::sema(
                    file,
                    span,
                    SemaErrorKind::WhereFailed { predicate, values },
                ));
            }
            Err(ConstError::Error(diagnostic)) => return Some(diagnostic.clone()),
            // Reported where the problem is.
            Err(ConstError::Reported | ConstError::Cycle) => {}
        }
    }
    None
}

/// The arguments as `T = int, N = 3`, after `for `, or nothing for a
/// definition without parameters.
fn values(db: &mut Db, def: DefId, args: List<Arg>) -> String {
    let params = items::instance_params(db, def);
    if params.is_empty() {
        return String::new();
    }
    let shown: Vec<String> = params
        .into_iter()
        .zip(db.types.list(args).to_vec())
        .map(|(param, arg)| {
            let name = items::param_name(db, param);
            let value = match arg {
                Arg::Ty(ty) => display::show(db, ty),
                Arg::Value(value) => display::show_value(db, value),
            };
            format!("{name} = {value}")
        })
        .collect();
    format!(" for {}", shown.join(", "))
}
