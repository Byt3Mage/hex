//! Which parameters of a type are plain (spec 10.16.3): code that has a value of
//! one can only move it, store it, and drop it. So a `drop` of the type cannot
//! look at the borrows in it, and they may have ended.
//!
//! What is allowed is listed here, and anything else makes a parameter not plain.
//! A part of the language that this file has never heard of may so refuse a program
//! for no reason, and cannot let a wrong one through.

use std::rc::Rc;

use hex_syntax::{ast::ItemKind, span::Span};

use crate::{
    bodies::within,
    db::Db,
    resolve::{DefId, DefKind, Res},
    types::{
        items::ParamKind,
        ty::{Arg, Bounds, TyId, TyKind},
    },
};

/// Whether each parameter of the struct or union `def` is plain, by index.
pub fn of(db: &mut Db, def: DefId) -> Rc<[bool]> {
    if let Some(known) = db.plain.get(&def) {
        return known.clone();
    }
    let found: Rc<[bool]> = find(db, def).into();
    db.plain.insert(def, found.clone());
    found
}

fn find(db: &mut Db, def: DefId) -> Vec<bool> {
    let generics = db.generics(def);
    let mut plain = vec![false; generics.params.len()];
    if !holds_data(db, def, &mut Vec::new()) {
        return plain;
    }
    for (is_plain, param) in plain.iter_mut().zip(&generics.params) {
        *is_plain = matches!(param.kind, ParamKind::Type(bounds) if gives_nothing(db, bounds));
    }
    let Some((parsed, ItemKind::Struct(decl) | ItemKind::Union(decl))) = db.decl(def) else {
        unreachable!("only a struct or a union has fields");
    };
    let ast = &parsed.ast;
    let fields = ast.list(decl.fields).iter().filter_map(|field| field.ty);
    let fields: Vec<Span> = fields.map(|ty| ast[ty].span).collect();
    for (expr, res) in db.resolution(def).names.iter() {
        if fields.iter().any(|&field| within(ast[expr].span, field)) {
            continue;
        }
        match *res {
            Res::Generic { owner, index } if owner == def => plain[index as usize] = false,
            // All of them are in it.
            Res::SelfType(_) => plain.fill(false),
            _ => {}
        }
    }
    plain
}

/// Whether nothing in `bounds` lets code look at a value.
fn gives_nothing(db: &Db, bounds: Bounds) -> bool {
    db.types.list(bounds.traits).iter().all(|&id| {
        let def = db.types.trait_ref(id).def;
        matches!(db.core_name(def), Some("Sized" | "Copy" | "Send" | "Sync" | "Bits"))
    })
}

/// Whether the fields of `def` are made only of data and of its parameters. A function
/// value or an `any(...)` could have been made where a parameter was known, and may
/// look at a value of it. `seen` has the declarations that are being looked at.
fn holds_data(db: &mut Db, def: DefId, seen: &mut Vec<DefId>) -> bool {
    if seen.contains(&def) {
        return true;
    }
    seen.push(def);
    if !matches!(db.def(def).kind, DefKind::Struct | DefKind::Union) {
        return false;
    }
    let mut left: Vec<TyId> = db.fields(def).fields.iter().map(|field| field.ty).collect();
    while let Some(ty) = left.pop() {
        let kind = db.types.kind(ty);
        let is_data = match kind {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Void
            | TyKind::Never
            | TyKind::Str
            | TyKind::Int { .. }
            | TyKind::Size { .. }
            | TyKind::Float { .. }
            | TyKind::Param(_)
            | TyKind::Ref { .. }
            | TyKind::Raw { .. }
            | TyKind::Own(_)
            | TyKind::Array(..)
            | TyKind::Slice(_)
            | TyKind::Simd(..)
            | TyKind::Pattern { .. }
            | TyKind::Record { .. } => true,
            TyKind::Named { def, .. } => holds_data(db, def, seen),
            _ => false,
        };
        if !is_data {
            return false;
        }
        db.types.each_part(kind, &mut |part| {
            if let Arg::Ty(part) = part {
                left.push(part);
            }
        });
    }
    true
}
