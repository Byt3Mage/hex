//! Types and trait references as text, written the way the source writes
//! them, for error messages and tests.

use super::{
    infer::VALUE_VARS,
    items,
    poly::{Atom, Poly},
    ty::{Arg, Field, List, PolyId, Prim, TraitRef, TraitRefId, TyId, TyKind, VarKind},
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
};

/// `ty` as written in source, for messages. A type nests as deep as a
/// program writes it, so each level runs through `stack::deep`.
pub fn show(db: &mut Db, ty: TyId) -> String {
    crate::stack::deep(|| show_kind(db, ty))
}

fn show_kind(db: &mut Db, ty: TyId) -> String {
    match db.types.kind(ty) {
        TyKind::Prim(prim) => prim.name().to_string(),
        TyKind::Ref { mutable, to } => format!("&{}{}", if mutable { "mut " } else { "" }, show(db, to)),
        TyKind::Raw(to) => format!("*raw {}", show(db, to)),
        TyKind::Optional(to) => format!("?{}", show(db, to)),
        TyKind::Array(elem, len) => format!("[{}; {}]", show(db, elem), show_value(db, len)),
        TyKind::Slice(elem) => format!("[{}]", show(db, elem)),
        TyKind::Fn { params, ret } => {
            let params: Vec<String> = db
                .types
                .list(params)
                .to_vec()
                .into_iter()
                .map(|p| show(db, p))
                .collect();
            format!("fn({}): {}", params.join(", "), show(db, ret))
        }
        TyKind::Named { def, args } => {
            let name = def_name(db, def);
            with_args(db, def, name, args)
        }
        TyKind::Record { union, fields } => {
            let fields: Vec<String> = db
                .types
                .list(fields)
                .to_vec()
                .into_iter()
                .map(|(field, ty)| match field {
                    Field::Named(name) => {
                        let name = db.name(name).to_string();
                        format!("{name}: {}", show(db, ty))
                    }
                    Field::Index(_) => show(db, ty),
                })
                .collect();
            let keyword = if union { "union" } else { "struct" };
            format!("{keyword} {{ {} }}", fields.join(", "))
        }
        TyKind::Enum { backing, variants } => {
            let variants: Vec<String> = db
                .types
                .list(variants)
                .iter()
                .map(|&(name, value)| format!("{} = {value}", db.name(name)))
                .collect();
            format!("enum({}) {{ {} }}", show(db, backing), variants.join(", "))
        }
        // A bare `any` has no bounds and is written without brackets.
        TyKind::Any(traits) if traits.is_empty() => "any".to_string(),
        TyKind::Any(traits) => format!("any({})", show_traits(db, traits)),
        TyKind::Param(param) => items::param_name(db, param),
        TyKind::Assoc { of, item, .. } => format!("{}::{}", show(db, of), def_name(db, item)),
        TyKind::Call { def, args } => {
            let name = def_name(db, def);
            with_args(db, def, name, args)
        }
        TyKind::Var(_, VarKind::Any) => "_".to_string(),
        TyKind::Var(_, VarKind::Int) => "{integer}".to_string(),
        TyKind::Var(_, VarKind::Float) => "{float}".to_string(),
        TyKind::Type(bounds) if bounds.is_empty() => "type".to_string(),
        TyKind::Type(bounds) => format!("type({})", show_traits(db, bounds)),
        TyKind::Closure { params, ret, .. } => {
            let params: Vec<String> = db
                .types
                .list(params)
                .to_vec()
                .into_iter()
                .map(|p| show(db, p))
                .collect();
            format!("closure({}): {}", params.join(", "), show(db, ret))
        }
        TyKind::Error(_) => "{error}".to_string(),
    }
}

pub fn show_trait(db: &mut Db, trait_ref: TraitRef) -> String {
    let name = def_name(db, trait_ref.def);
    let mut text = with_args(db, trait_ref.def, name, trait_ref.args);
    for (item, ty) in db.types.list(trait_ref.assoc).to_vec() {
        text = format!("{text}<{} = {}>", def_name(db, item), show(db, ty));
    }
    text
}

fn show_traits(db: &mut Db, traits: List<TraitRefId>) -> String {
    let traits: Vec<TraitRef> = db.types.trait_refs(traits).collect();
    let shown: Vec<String> = traits.into_iter().map(|t| show_trait(db, t)).collect();
    shown.join(", ")
}

/// `name`, or `name(a, b)` when there are arguments.
fn with_args(db: &mut Db, def: DefId, name: String, args: List<Arg>) -> String {
    if args.is_empty() {
        return name;
    }
    let args = show_args(db, def, db.types.list(args).to_vec().into_iter().enumerate());
    format!("{name}({})", args.join(", "))
}

/// Each argument of `def`'s own generic parameters, by its position among
/// them: a type as `show` writes it, and a value as its parameter's type
/// writes it (see `show_param_value`).
pub fn show_args(db: &mut Db, def: DefId, args: impl Iterator<Item = (usize, Arg)>) -> Vec<String> {
    args.map(|(index, arg)| match arg {
        Arg::Ty(ty) => show(db, ty),
        Arg::Value(value) => show_param_value(db, def, index, value),
    })
    .collect()
}

/// The value argument of `def`'s generic parameter at `index`: `true` or
/// `false` for a `bool`, a quoted character for a `char`, and otherwise as
/// `show_value` writes it.
pub fn show_param_value(db: &mut Db, def: DefId, index: usize, value: PolyId) -> String {
    let generics = db.generics(def);
    let ty = generics.params.get(index).map(|param| param.ty);
    let number = db.types.poly(value).as_constant();
    match (ty.map(|ty| db.types.kind(ty)), number) {
        (Some(TyKind::Prim(Prim::Bool)), Some(n)) => (n != 0).to_string(),
        (Some(TyKind::Prim(Prim::Char)), Some(n)) => match u32::try_from(n).ok().and_then(char::from_u32) {
            Some(c) => format!("{c:?}"),
            None => show_value(db, value),
        },
        _ => show_value(db, value),
    }
}

/// A value argument as it is written: a polynomial, or a value computed at
/// compile time.
pub fn show_value(db: &mut Db, value: PolyId) -> String {
    let poly = db.types.poly(value).clone();
    show_poly(db, &poly)
}

/// A polynomial as a sum of products, such as `W * H + 1`.
pub fn show_poly(db: &mut Db, poly: &Poly) -> String {
    if poly.terms().is_empty() {
        return "0".to_string();
    }
    let mut parts = Vec::new();
    for (monomial, coefficient) in poly.terms() {
        let mut factors: Vec<String> = Vec::new();
        if monomial.is_empty() || (*coefficient != 1) {
            factors.push(coefficient.to_string());
        }
        for atom in monomial.iter() {
            let factor = match atom {
                // A value not inferred yet is shown as `_`, like a type.
                Atom::Param(param) if param.owner == VALUE_VARS => "_".to_string(),
                Atom::Param(param) => items::param_name(db, *param),
                Atom::Op(term) => {
                    let (lhs, rhs) = (show_operand(db, &term.lhs), show_operand(db, &term.rhs));
                    format!("({lhs} {} {rhs})", term.op.symbol())
                }
                Atom::Static(id) => show_static(db, *id),
                // A value that could not be worked out, as an erroneous
                // type is shown.
                Atom::Error(_) => "{error}".to_string(),
                // A comptime argument not computed yet, as it is written.
                Atom::Comptime(term) => {
                    let file = db.def(term.key.owner).file;
                    let span = db.file_ast(file).ast[term.key.expr].span;
                    db.sources.get(file).text[span.range()].to_string()
                }
            };
            factors.push(factor);
        }
        parts.push(factors.join(" * "));
    }
    parts.join(" + ")
}

/// A value computed at compile time: a string as its text, anything else
/// by its type, as `<value of T>`.
fn show_static(db: &mut Db, id: crate::comptime::statics::StaticId) -> String {
    let value = db.statics.get(id).clone();
    let str_ref = matches!(db.types.kind(value.ty), TyKind::Ref { to, .. } if matches!(db.types.kind(to), TyKind::Prim(crate::sema::ty::Prim::Str)));
    match (str_ref, value.objects().get(1)) {
        (true, Some(text)) => format!("{:?}", String::from_utf8_lossy(&text.bytes)),
        (true, None) => "\"\"".to_string(),
        (false, _) => format!("<value of {}>", show(db, value.ty)),
    }
}

/// An operand of an opaque term, in brackets when it is a sum.
fn show_operand(db: &mut Db, poly: &Poly) -> String {
    match poly.terms().len() > 1 {
        true => format!("({})", show_poly(db, poly)),
        false => show_poly(db, poly),
    }
}

/// Writes the full path of `def`, from its package down, such as
/// `game::physics::Body`. An item of `core` is written by its name alone,
/// the name its root binds it under, whichever module declares it. This
/// is the path in ABI names and the order of the traits of an `any(..)`.
pub fn write_path(db: &Db, def: DefId, out: &mut impl core::fmt::Write) -> core::fmt::Result {
    let data = db.def(def);
    if let Some(parent) = data.parent {
        let in_core_module = (data.package == db.core_package()) && (db.def(parent).kind == DefKind::Module);
        if !in_core_module {
            write_path(db, parent, out)?;
            out.write_str("::")?;
        }
    }
    out.write_str(data.name.map_or("", |name| db.name(name)))
}

/// The name a definition is declared with; empty for an impl.
pub fn def_name(db: &Db, def: DefId) -> String {
    db.def(def).name.map(|n| db.name(n).to_string()).unwrap_or_default()
}
