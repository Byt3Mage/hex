//! Types and trait references as text, written the way the source writes
//! them, for error messages and tests.

use super::{
    items,
    poly::Poly,
    ty::{Arg, Field, TraitRef, TyId, TyKind},
};
use crate::{db::Db, resolve::DefId};

pub fn show(db: &mut Db, ty: TyId) -> String {
    match db.types.kind(ty).clone() {
        TyKind::Prim(prim) => prim.name().to_string(),
        TyKind::Ref { mutable, to } => format!("&{}{}", if mutable { "mut " } else { "" }, show(db, to)),
        TyKind::Raw(to) => format!("*raw {}", show(db, to)),
        TyKind::Optional(to) => format!("?{}", show(db, to)),
        TyKind::Array(elem, len) => format!("[{}; {}]", show(db, elem), show_poly(db, &len)),
        TyKind::Slice(elem) => format!("[{}]", show(db, elem)),
        TyKind::Fn { params, ret } => {
            let params: Vec<String> = params.iter().map(|&p| show(db, p)).collect();
            format!("fn({}): {}", params.join(", "), show(db, ret))
        }
        TyKind::Named { def, args } => {
            let name = def_name(db, def);
            with_args(db, name, &args)
        }
        TyKind::Record { union, fields } => {
            let fields: Vec<String> = fields
                .iter()
                .map(|&(field, ty)| match field {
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
            let variants: Vec<String> = variants
                .iter()
                .map(|&(name, value)| format!("{} = {value}", db.name(name)))
                .collect();
            format!("enum({}) {{ {} }}", show(db, backing), variants.join(", "))
        }
        // A bare `any` has no bounds and is written without brackets.
        TyKind::Any(traits) if traits.is_empty() => "any".to_string(),
        TyKind::Any(traits) => format!("any({})", show_traits(db, &traits)),
        TyKind::Param(param) => items::param_name(db, param),
        TyKind::Assoc { of, item } => format!("{}::{}", show(db, of), def_name(db, item)),
        TyKind::Var(_) => "_".to_string(),
        TyKind::Type(bounds) if bounds.is_empty() => "type".to_string(),
        TyKind::Type(bounds) => format!("type({})", show_traits(db, &bounds)),
        TyKind::Error => "{error}".to_string(),
    }
}

pub fn show_trait(db: &mut Db, trait_ref: &TraitRef) -> String {
    let name = def_name(db, trait_ref.def);
    let mut text = with_args(db, name, &trait_ref.args);
    for &(item, ty) in trait_ref.assoc.iter() {
        text = format!("{text}<{} = {}>", def_name(db, item), show(db, ty));
    }
    text
}

fn show_traits(db: &mut Db, traits: &[TraitRef]) -> String {
    let shown: Vec<String> = traits.iter().map(|t| show_trait(db, t)).collect();
    shown.join(", ")
}

/// `name`, or `name(a, b)` when there are arguments.
fn with_args(db: &mut Db, name: String, args: &[Arg]) -> String {
    if args.is_empty() {
        return name;
    }
    let args: Vec<String> = args
        .iter()
        .map(|arg| match arg {
            Arg::Ty(ty) => show(db, *ty),
            Arg::Value(value) => show_poly(db, value),
        })
        .collect();
    format!("{name}({})", args.join(", "))
}

/// A polynomial as a sum of products, such as `W * H + 1`.
fn show_poly(db: &mut Db, poly: &Poly) -> String {
    if poly.terms().is_empty() {
        return "0".to_string();
    }
    let mut parts = Vec::new();
    for (monomial, coefficient) in poly.terms() {
        let mut factors: Vec<String> = Vec::new();
        if monomial.is_empty() || (*coefficient != 1) {
            factors.push(coefficient.to_string());
        }
        for &param in monomial.iter() {
            factors.push(items::param_name(db, param));
        }
        parts.push(factors.join(" * "));
    }
    parts.join(" + ")
}

fn def_name(db: &Db, def: DefId) -> String {
    db.def(def).name.map(|n| db.name(n).to_string()).unwrap_or_default()
}
