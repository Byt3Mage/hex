//! User attributes: `[[e1, e2]]` before an item, a field, a union or enum
//! variant, or a parameter of a declared function (spec 4.6.8–4.6.12).
//! Each is an expression computed at compile time on its own, like a
//! `where` predicate (`predicates`), whose value's type implements
//! `core::Attribute` and holds no `&mut`. Attributes never change how a
//! program compiles; only reflection reads them, as the `attrs` of a
//! description (spec 7.8.16).
//!
//! An attribute on a struct or union, or on one of its fields, may name
//! the type's parameters, and is then computed for each instance a
//! description lists it for. Any other must not name a generic
//! parameter, and is computed once. Each is checked at the definition
//! (`diagnostics`), and one that names no parameter is computed there
//! too, so a trap in it is reported where it is written.

use super::{
    errors::SemaErrorKind,
    traits::{self, Answer},
    ty::{Arg, List, TyId},
};
use crate::{
    comptime::{ConstError, statics::StaticId},
    db::Db,
    diagnostics::Diagnostic,
    mir::instance::{ComptimeExpr, EnvId, Item, Part, is_closed},
    resolve::{DefId, DefKind},
    syntax::ast::{ExprId, ItemKind},
};

/// What an attribute is written on, inside the item `def` it belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    /// The item itself.
    Item,
    /// Field or variant `index` of a struct or union.
    Field(usize),
    /// Variant `index` of a plain enum.
    Variant(usize),
    /// Parameter `index` of a function, comptime parameters counted.
    Param(usize),
}

/// One attribute, as a description lists it: the type of its value, and
/// the value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AttrValue {
    pub ty: TyId,
    pub value: StaticId,
}

/// The attribute expressions written on `target` of `def`, in source
/// order; none for a target the item does not have.
pub fn exprs(db: &mut Db, def: DefId, target: Target) -> Vec<ExprId> {
    let Some(item) = db.def(def).item else { return Vec::new() };
    let parsed = db.file_ast(db.def(def).decl_file);
    let ast = &parsed.ast;
    let list = match (target, &ast[item].kind) {
        (Target::Item, _) => ast[item].user_attrs,
        (Target::Field(index), ItemKind::Struct(decl) | ItemKind::Union(decl)) => {
            match ast.list(decl.fields).get(index) {
                Some(field) => field.user_attrs,
                None => return Vec::new(),
            }
        }
        (Target::Variant(index), ItemKind::Enum(decl)) => match ast.list(decl.variants).get(index) {
            Some(variant) => variant.user_attrs,
            None => return Vec::new(),
        },
        (Target::Param(index), ItemKind::Fn(decl)) => match ast.list(decl.params).get(index) {
            Some(param) => param.user_attrs,
            None => return Vec::new(),
        },
        _ => return Vec::new(),
    };
    ast.list(list).to_vec()
}

/// Every target of `def` that can carry attributes.
fn targets(db: &mut Db, def: DefId) -> Vec<Target> {
    let mut out = vec![Target::Item];
    let Some(item) = db.def(def).item else { return out };
    let parsed = db.file_ast(db.def(def).decl_file);
    let ast = &parsed.ast;
    match &ast[item].kind {
        ItemKind::Struct(decl) | ItemKind::Union(decl) => {
            out.extend((0..ast.list(decl.fields).len()).map(Target::Field));
        }
        ItemKind::Enum(decl) => out.extend((0..ast.list(decl.variants).len()).map(Target::Variant)),
        ItemKind::Fn(decl) => out.extend((0..ast.list(decl.params).len()).map(Target::Param)),
        _ => {}
    }
    out
}

/// The attribute `expr` of `def`, as an expression computed on its own.
pub fn key(def: DefId, expr: ExprId) -> ComptimeExpr {
    ComptimeExpr {
        owner: def,
        expr,
        ty: None,
        env: EnvId::EMPTY,
        part: Part::Whole,
    }
}

/// Whether an attribute on `target` of `def` may name generic parameters
/// (spec 4.6.12): one on a struct or union, or on its fields.
fn may_be_generic(db: &mut Db, def: DefId, target: Target) -> bool {
    matches!(db.def(def).kind, DefKind::Struct | DefKind::Union) && matches!(target, Target::Item | Target::Field(_))
}

/// The errors of the attributes of `def`, reported at the definition:
/// those of checking each on its own, a value whose type does not
/// implement `Attribute` or holds a `&mut`, a generic parameter named
/// where none may be, and those of computing each that names none.
pub fn diagnostics(db: &mut Db, def: DefId) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for target in targets(db, def) {
        for expr in exprs(db, def, target) {
            let key = key(def, expr);
            let typed = db.typed_comptime(key);
            if !typed.diagnostics.is_empty() {
                out.extend(typed.diagnostics.iter().cloned());
                continue;
            }
            let Some(ty) = typed.value_ty else { continue };
            let file = db.def(def).decl_file;
            let span = db.file_ast(file).ast[expr].span;
            let closed = is_closed(db, key);
            if !closed && !may_be_generic(db, def, target) {
                out.push(Diagnostic::sema(file, span, SemaErrorKind::AttrGeneric));
                continue;
            }
            if db.types.is_error(ty) {
                continue;
            }
            let attribute = db.lang.attribute;
            if let Answer::No = traits::solve(db, attribute, List::EMPTY, ty) {
                let ty = super::display::show(db, ty);
                out.push(Diagnostic::sema(file, span, SemaErrorKind::AttrNotAttribute { ty }));
                continue;
            }
            if super::items::holds(db, ty, super::items::Holds::MutRef) {
                let ty = super::display::show(db, ty);
                out.push(Diagnostic::sema(file, span, SemaErrorKind::AttrMutable { ty }));
                continue;
            }
            if closed
                && let Err(ConstError::Error(diagnostic)) =
                    &*crate::comptime::evaluate(db, Item::Comptime(key), List::EMPTY)
            {
                out.push(diagnostic.clone());
            }
        }
    }
    out
}

/// The attributes on `target` of `def`, computed for `args`, the
/// arguments of an instance of `def` in instance order (see
/// `mir::instance`), each with the type of its value; the first error of
/// computing one otherwise. One with errors of its own, reported at the
/// definition, gives `ConstError::Reported`.
pub fn values(db: &mut Db, def: DefId, target: Target, args: List<Arg>) -> Result<Vec<AttrValue>, ConstError> {
    let mut out = Vec::new();
    for expr in exprs(db, def, target) {
        let key = key(def, expr);
        let typed = db.typed_comptime(key);
        if !typed.diagnostics.is_empty() {
            let reported = db.reported_in(&typed.diagnostics);
            match reported {
                Some(reported) => return Err(ConstError::Reported(reported)),
                None => continue,
            }
        }
        let args = match is_closed(db, key) {
            true => List::EMPTY,
            false => args,
        };
        let value = crate::comptime::evaluate(db, Item::Comptime(key), args)
            .as_ref()
            .clone()?;
        let ty = value.ty;
        let value = db.statics.intern(value);
        out.push(AttrValue { ty, value });
    }
    Ok(out)
}
