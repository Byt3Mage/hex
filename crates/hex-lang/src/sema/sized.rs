//! Which types can be held by value. `str`, `[T]`, `any` and libraries'
//! resource types have no size of their own: they exist only behind
//! references and raw pointers (sections 5.2 and 12.3). A type holds one
//! by value when it is one, or when one is a field, an element or the
//! value of an optional inside it, at any depth: `[str; 2]`, `?any`, a
//! struct with a field of type `str`, and `List(str)`, whose buffer is a
//! `[str]`. What a reference points at may be unsized itself, `&str`, but
//! its parts are held by value all the same: the elements of `&[str]`
//! would be.
//!
//! A generic parameter may stand for an unsized type; it is checked for
//! each instance, once its argument is known (`mir::instance::check`).
//!
//! # Summaries
//!
//! A struct or union is looked inside once, through its declared fields,
//! in terms of its own parameters (`Held`), never through its fields with
//! arguments put in. A type may name itself with arguments that grow, as
//! `next: ?&S(?T)` inside `S(T)` does, and a walk through the fields of
//! each type it reaches would never end; a walk through summaries only
//! follows the arguments as written, which are finite. Definitions that
//! hold one another are summarised together, until nothing changes.

use std::rc::Rc;

use super::{
    items::{self, AdtKind},
    subst::Subst,
    ty::{Arg, Prim, TyId, TyKind},
};
use crate::{
    db::{Db, QueryFrame},
    fx::HashMap,
    layout::is_unsized,
    resolve::DefId,
    stack,
};

/// What a struct or union holds, in terms of its own parameters.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Held {
    /// For each parameter, whether its argument is held by value with no
    /// reference on the way, as the `T` of `x: ?T`.
    pub strict: Vec<bool>,
    /// For each parameter, whether its argument is held by value, perhaps
    /// behind a reference, as the `T` of `x: &[T]`.
    pub value: Vec<bool>,
    /// For each parameter, whether a reference or raw pointer points at
    /// its argument, as the `T` of `x: &T`, where it may be unsized.
    pub pointee: Vec<bool>,
    /// The structs and unions held by value with no reference on the way.
    pub defs: Vec<DefId>,
    /// An unsized type held by value, whatever the arguments, in terms of
    /// the parameters.
    pub unsized_type: Option<TyId>,
}

/// The summary of the struct or union `def`; empty for any other
/// definition.
pub fn held(db: &mut Db, def: DefId) -> Rc<Held> {
    if let Some(held) = db.held.get(&def) {
        return held.clone();
    }
    summarise(db, def)
}

/// Summarises `def` and every struct or union its fields reach, together,
/// until nothing changes. A definition whose fields are being lowered
/// further up is taken to hold nothing: what it holds is found again
/// once it is lowered, so nothing summarised then is kept.
fn summarise(db: &mut Db, def: DefId) -> Rc<Held> {
    let mut order = vec![def];
    let mut complete = true;
    let mut next = 0;
    while next < order.len() {
        let at = order[next];
        next += 1;
        if db.is_active(QueryFrame::Adt(at)) {
            complete = false;
            continue;
        }
        for field in fields(db, at) {
            named_in(db, field, &mut order);
        }
    }
    let mut table: HashMap<DefId, Held> = HashMap::default();
    for &at in &order {
        let count = held_params(db, at);
        let empty = vec![false; count];
        let held = Held {
            strict: empty.clone(),
            value: empty.clone(),
            pointee: empty,
            ..Held::default()
        };
        table.insert(at, held);
    }
    loop {
        let mut changed = false;
        for &at in &order {
            if db.is_active(QueryFrame::Adt(at)) {
                continue;
            }
            let mut summary = Summary::of(db, at, &table);
            // The unsized type first found is kept: what it is only names
            // it in a message, and a type found through the definition
            // itself would grow with each round.
            if let Some(kept) = table.get(&at).and_then(|held| held.unsized_type) {
                summary.unsized_type = Some(kept);
            }
            if table.get(&at) != Some(&summary) {
                table.insert(at, summary);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let found = Rc::new(table.get(&def).cloned().unwrap_or_default());
    if complete {
        for (at, held) in table {
            db.held.insert(at, Rc::new(held));
        }
    }
    found
}

/// How many parameters the struct or union `def` has.
fn held_params(db: &mut Db, def: DefId) -> usize {
    db.generics(def).params.len()
}

/// The declared field types of the struct or union `def`, in terms of its
/// parameters; none for any other definition.
fn fields(db: &mut Db, def: DefId) -> Vec<TyId> {
    if !matches!(
        db.def(def).kind,
        crate::resolve::DefKind::Struct | crate::resolve::DefKind::Union
    ) {
        return Vec::new();
    }
    match &db.adt(def).kind {
        AdtKind::Struct(fields) | AdtKind::Union(fields) => fields.iter().map(|&(_, ty)| ty).collect(),
        AdtKind::Enum { .. } => Vec::new(),
    }
}

/// Adds to `order` each struct or union named anywhere in `ty`.
fn named_in(db: &mut Db, ty: TyId, order: &mut Vec<DefId>) {
    stack::deep(|| {
        if let TyKind::Named { def, .. } = db.types.kind(ty)
            && !order.contains(&def)
            && matches!(
                db.def(def).kind,
                crate::resolve::DefKind::Struct | crate::resolve::DefKind::Union
            )
        {
            order.push(def);
        }
        let mut parts = Vec::new();
        db.types.each_part(db.types.kind(ty), &mut |part| {
            if let Arg::Ty(part) = part {
                parts.push(part);
            }
        });
        for part in parts {
            named_in(db, part, order);
        }
    })
}

/// Where a part of a field's type is held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    /// By value, with no reference on the way.
    Strict,
    /// By value, behind a reference.
    Behind,
}

/// The summary of one definition being worked out, from the summaries of
/// the others so far.
struct Summary<'a> {
    owner: DefId,
    table: &'a HashMap<DefId, Held>,
    held: Held,
}

impl Summary<'_> {
    fn of(db: &mut Db, owner: DefId, table: &HashMap<DefId, Held>) -> Held {
        let count = held_params(db, owner);
        let empty = vec![false; count];
        let held = Held {
            strict: empty.clone(),
            value: empty.clone(),
            pointee: empty,
            ..Held::default()
        };
        let mut summary = Summary { owner, table, held };
        for field in fields(db, owner) {
            summary.value(db, field, Mode::Strict);
        }
        summary.held
    }

    /// The summary of `def`: the one being worked out, or the one kept.
    fn of_other(&self, db: &mut Db, def: DefId) -> Held {
        match self.table.get(&def) {
            Some(held) => held.clone(),
            None => (*held(db, def)).clone(),
        }
    }

    /// Notes what a value of type `ty`, held as `mode` says, holds.
    fn value(&mut self, db: &mut Db, ty: TyId, mode: Mode) {
        stack::deep(|| {
            if is_unsized(db, ty) {
                self.held.unsized_type.get_or_insert(ty);
                return;
            }
            match db.types.kind(ty) {
                TyKind::Param(param) if param.owner == self.owner => {
                    let index = param.index as usize;
                    if let Some(flag) = self.held.value.get_mut(index) {
                        *flag = true;
                    }
                    if mode == Mode::Strict
                        && let Some(flag) = self.held.strict.get_mut(index)
                    {
                        *flag = true;
                    }
                }
                TyKind::Array(elem, _) | TyKind::Optional(elem) => self.value(db, elem, mode),
                TyKind::Record { fields, .. } => {
                    let fields: Vec<TyId> = db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
                    for field in fields {
                        self.value(db, field, mode);
                    }
                }
                TyKind::Ref { to, .. } | TyKind::Raw(to) => self.pointee(db, to),
                TyKind::Named { def, args } => {
                    if items::is_resource(db, ty) {
                        self.held.unsized_type.get_or_insert(ty);
                        return;
                    }
                    if !matches!(
                        db.def(def).kind,
                        crate::resolve::DefKind::Struct | crate::resolve::DefKind::Union
                    ) {
                        return;
                    }
                    if mode == Mode::Strict && !self.held.defs.contains(&def) {
                        self.held.defs.push(def);
                    }
                    let other = self.of_other(db, def);
                    if self.held.unsized_type.is_none()
                        && let Some(part) = other.unsized_type
                    {
                        // The unsized type itself, with this field's
                        // arguments put in, for the message.
                        let part = Subst::of_params(&db.types, def, args).ty(db, part);
                        self.held.unsized_type = Some(part);
                    }
                    let args = db.types.list(args).to_vec();
                    for (index, arg) in args.into_iter().enumerate() {
                        let Arg::Ty(arg) = arg else { continue };
                        let flag = |flags: &Vec<bool>| flags.get(index).copied().unwrap_or(false);
                        if flag(&other.strict) {
                            self.value(db, arg, mode);
                        } else if flag(&other.value) {
                            self.value(db, arg, Mode::Behind);
                        }
                        if flag(&other.pointee) {
                            self.pointee(db, arg);
                        }
                    }
                }
                _ => {}
            }
        })
    }

    /// Notes what a reference to `ty` holds: `ty` may be unsized itself,
    /// but its parts are held by value.
    fn pointee(&mut self, db: &mut Db, ty: TyId) {
        match db.types.kind(ty) {
            TyKind::Param(param) if param.owner == self.owner => {
                if let Some(flag) = self.held.pointee.get_mut(param.index as usize) {
                    *flag = true;
                }
            }
            TyKind::Slice(elem) => self.value(db, elem, Mode::Behind),
            TyKind::Prim(Prim::Str) | TyKind::Any(_) => {}
            _ if items::is_resource(db, ty) => {}
            _ => self.value(db, ty, Mode::Behind),
        }
    }
}

/// Whether the struct or union `def` holds a value of its own type, with
/// no reference on the way, directly or through other definitions, which
/// would give it no finite size.
pub fn contains_itself(db: &mut Db, def: DefId) -> bool {
    let mut reached: Vec<DefId> = held(db, def).defs.clone();
    let mut next = 0;
    while next < reached.len() {
        let at = reached[next];
        next += 1;
        if at == def {
            return true;
        }
        for other in held(db, at).defs.iter().copied() {
            if !reached.contains(&other) {
                reached.push(other);
            }
        }
    }
    false
}

/// The error for the struct or union `def` holding a value of its own type
/// (see `contains_itself`), at its name.
pub fn contains_itself_error(db: &mut Db, def: DefId) -> crate::diagnostics::Diagnostic {
    let data = db.def(def).clone();
    let name = super::display::def_name(db, def);
    let kind = super::errors::SemaErrorKind::ContainsItself { name };
    crate::diagnostics::Diagnostic::sema(data.decl_file, data.name_span, kind)
}

/// The unsized type a value of type `ty` would hold by value, if any: `ty`
/// itself, or one of its parts. A struct or union is looked inside through
/// its summary, with its arguments as written.
pub fn unsized_part(db: &mut Db, ty: TyId) -> Option<TyId> {
    stack::deep(|| {
        if is_unsized(db, ty) {
            return Some(ty);
        }
        match db.types.kind(ty) {
            TyKind::Array(elem, _) | TyKind::Optional(elem) => unsized_part(db, elem),
            TyKind::Ref { to, .. } | TyKind::Raw(to) => unsized_pointee(db, to),
            TyKind::Record { fields, .. } => {
                let fields: Vec<TyId> = db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
                fields.into_iter().find_map(|field| unsized_part(db, field))
            }
            TyKind::Named { def, args } => {
                if items::is_resource(db, ty) {
                    return Some(ty);
                }
                let summary = held(db, def);
                if let Some(part) = summary.unsized_type {
                    return Some(Subst::of_params(&db.types, def, args).ty(db, part));
                }
                let args = db.types.list(args).to_vec();
                for (index, arg) in args.into_iter().enumerate() {
                    let Arg::Ty(arg) = arg else { continue };
                    let flag = |flags: &Vec<bool>| flags.get(index).copied().unwrap_or(false);
                    if flag(&summary.value)
                        && let Some(part) = unsized_part(db, arg)
                    {
                        return Some(part);
                    }
                    if flag(&summary.pointee)
                        && let Some(part) = unsized_pointee(db, arg)
                    {
                        return Some(part);
                    }
                }
                None
            }
            _ => None,
        }
    })
}

/// The unsized type held by what a reference to `ty` points at, which may
/// itself be unsized.
fn unsized_pointee(db: &mut Db, ty: TyId) -> Option<TyId> {
    match db.types.kind(ty) {
        TyKind::Slice(elem) => unsized_part(db, elem),
        TyKind::Prim(Prim::Str) | TyKind::Any(_) => None,
        _ if items::is_resource(db, ty) => None,
        _ => unsized_part(db, ty),
    }
}
