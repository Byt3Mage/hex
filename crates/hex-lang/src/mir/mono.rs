//! Monomorphization: finding everything a program needs compiled. Starting
//! from the root instances, every body is lowered and scanned for the
//! instances it uses, until no new ones appear. Generic functions are
//! compiled once per set of arguments they are used with, and only those.
//!
//! A body uses an instance when it calls it, takes it as a function value,
//! or reads the constant it names. A `#[native]` or `#[syscall]` function
//! is left out: a library or the runtime supplies it, so it has no body to
//! compile. A coercion of `&T`
//! to `&any(Traits)` uses the vtables of `T` for each listed trait, and
//! those of their supertraits that they point at (`mir::vtable`); each
//! function in them is used too. An upcast uses no new vtable: every one
//! it reaches was made by the coercion that made the object.
//!
//! Generic code that uses itself with ever larger arguments, as `f<T>`
//! calling `f<&T>` or `f<N>` calling `f<N + 1>` does, has no last instance.
//! Each generic instance belongs to a chain started by a use in code
//! without generic arguments (its `Start`). An instance whose argument
//! types nest more than `DEPTH_LIMIT` levels deeper than those of the
//! chain's first instance, or that is nested in instances of its own item
//! more than `CHAIN_LIMIT` times along the chain, is reported at the use
//! that started the chain, and not collected (spec 12.8).
//!
//! Before an instance is lowered it is checked for its own arguments
//! (`instance::check`): its `where` predicates, and, for a body that is
//! checked per instance, that check and the values it computes at compile
//! time. An instance that fails is not lowered; its problems are reported
//! at the use that made it, except a failed predicate, which is reported
//! at the use that gave it its arguments: the use in code without generic
//! arguments that the chain of generic instances leading to it starts at.
//!
//! Every body collected runs at run time, so none may hold a value of a
//! comptime-only type (spec 5.6.4), such as a `TypeInfo`: a local of one
//! is reported where it is first assigned, or at its item's name.

use std::collections::hash_map::Entry;

use crate::fx::HashMap;

use super::{
    instance::{self, Instance, InstanceId, Item},
    place::Base,
    stmt::{Rvalue, Stmt},
    types,
    vtable::{self, Vtable, Word},
};
use crate::{
    db::{Db, Unchecked},
    diagnostics::Diagnostic,
    index::IdMap,
    resolve::{DefId, DefKind, PackageId},
    sema::{
        coerce::{Coercion, Pointee},
        errors::SemaErrorKind,
        items,
        tables::attributes::ForeignKind,
        ty::{Arg, TyId, TyKind},
    },
    source::FileId,
    syntax::span::Span,
};

/// Everything a program needs compiled.
#[derive(Clone, Debug, Default)]
pub struct Program {
    /// Every instance reachable from the roots, roots first, then in the
    /// order they were found. An instance that cannot be lowered (see
    /// `instance::check`) is left out, with its problems in `diagnostics`.
    pub instances: Vec<InstanceId>,
    pub vtables: Vec<Vtable>,
    /// The problems of instances that cannot be lowered: a `where`
    /// predicate that fails at the use that makes the instance, and the
    /// errors of an instance checked for its own arguments, each where it
    /// is, followed by a note at that use.
    pub diagnostics: Vec<Diagnostic>,
}

/// Every instance and vtable reachable from `roots`.
pub fn collect(db: &mut Db, roots: &[InstanceId]) -> Program {
    let mut program = Program::default();
    let mut seen: IdMap<InstanceId, ()> = IdMap::new();
    let mut vtables: HashMap<(TyId, TyId), usize> = HashMap::default();
    // The chain each generic instance belongs to, and the generic instance
    // that first used it, if any.
    let mut starts: IdMap<InstanceId, Start> = IdMap::new();
    let mut parents: IdMap<InstanceId, InstanceId> = IdMap::new();
    for &root in roots {
        if seen.insert(root, ()).is_none() && accept(db, root, None, None, &mut program) {
            program.instances.push(root);
        }
    }
    let mut next = 0;
    while next < program.instances.len() {
        let id = program.instances[next];
        next += 1;
        // An instance whose move check fails is reported, and what it uses
        // is not collected: it never runs. One that holds an error is walked
        // for its uses alone, so a use that made a broken instance is shown;
        // the error stops the compile before code is generated.
        // Vtables are made only for a body that passed its checks: one that
        // holds an error never runs, and its types may not fit together.
        let (body, verified) = match db.checked_body(id) {
            Ok(body) => (body, true),
            Err(Unchecked { erroneous: Some(body), .. }) => (body, false),
            Err(unchecked) => {
                for error in unchecked.errors.iter() {
                    if !program.diagnostics.contains(error) {
                        program.diagnostics.push(error.clone());
                    }
                }
                continue;
            }
        };
        let file = db.instances.get(id).owner().map(|def| db.def(def).file);
        let generic = db.instances.get(id).is_generic();
        let start = if generic { starts.get(&id).copied() } else { None };
        let origin = start.and_then(|start| start.at);
        let mut found: Vec<(InstanceId, Span)> = Vec::new();
        if verified {
            comptime_only_locals(db, id, &body, origin, &mut program);
        }
        for block in &body.blocks {
            for (stmt, &span) in block.stmts.iter().zip(&block.spans) {
                let Stmt::Assign(place, value) = stmt else { continue };
                for used in types::rvalue_instances(value) {
                    found.push((used, span));
                }
                for base in std::iter::once(place.base).chain(operand_bases(value)) {
                    if let Base::Const(id) = base {
                        found.push((id, span));
                    }
                }
                let Rvalue::Coerce(Coercion::Ref { pointee: Pointee::ToAny, .. }, operand, any_ref) = value else {
                    continue;
                };
                // The verifier checked that this converts a reference to a
                // reference to an `any(..)`.
                let from = types::operand_ty(db, &body, operand);
                if let (true, Some((ty, any))) = (verified, from.and_then(|from| pointees(db, from, *any_ref))) {
                    let mut pending = vtable::parts(db, any);
                    while let Some(part) = pending.pop() {
                        let Entry::Vacant(slot) = vtables.entry((ty, part)) else { continue };
                        // `parts` and supertrait words give only what
                        // `vtable::vtable` serves.
                        let Some(table) = vtable::vtable(db, ty, part) else { continue };
                        for word in table.words.iter() {
                            match *word {
                                Word::Method(method) => found.push((method, span)),
                                Word::Super(sup) => pending.push(sup),
                                // Kept as an internal error, which stops the
                                // compile.
                                Word::Unresolved => {}
                            }
                        }
                        slot.insert(program.vtables.len());
                        program.vtables.push(table);
                    }
                }
            }
        }
        for (used, span) in found {
            let at = file.map(|file| (file, span));
            let from = origin.or(at);
            if is_foreign(db, used) || seen.insert(used, ()).is_some() {
                continue;
            }
            let used_start = match start {
                Some(start) => {
                    parents.insert(used, id);
                    start
                }
                None => Start { at, depth: arg_depth(db, used) },
            };
            starts.insert(used, used_start);
            if grows_past_limits(db, used, used_start, &parents, &mut program) {
                continue;
            }
            if accept(db, used, at, from, &mut program) {
                program.instances.push(used);
            }
        }
    }
    program
}

/// Reports the first local of `body`, the body of instance `id` that runs
/// at run time, whose type is comptime-only (spec 5.6.4): at `origin`, the use that started a
/// generic instance's chain, or where the local is first assigned, or at
/// the item's name. One such value usually brings others with it, such as
/// the iterator of a loop over a description's fields, so only the first
/// is reported.
fn comptime_only_locals(
    db: &mut Db,
    id: InstanceId,
    body: &super::Body,
    origin: Option<(FileId, Span)>,
    program: &mut Program,
) {
    // A constant, an expression computed on its own, and a function with a
    // parameter or result of comptime-only type (spec 5.6.5) run only at
    // compile time; run-time code that names such a function holds a value
    // of comptime-only function type, which is reported where it does.
    let at_compile_time = match db.instances.get(id).item {
        super::Item::Comptime(_) => true,
        super::Item::Def(def) => {
            (db.def(def).kind == crate::resolve::DefKind::Const) || items::runs_at_compile_time(db, def)
        }
        super::Item::Closure(_) | super::Item::Glue(..) => false,
    };
    if at_compile_time {
        return;
    }
    for (index, local) in body.locals.iter().enumerate() {
        if !items::comptime_only(db, local.ty) {
            continue;
        }
        let assigned = body.blocks.iter().find_map(|block| {
            block
                .stmts
                .iter()
                .zip(&block.spans)
                .find_map(|(stmt, &span)| match stmt {
                    Stmt::Assign(place, _) if place.base == Base::Local(super::Local::new(index)) => Some(span),
                    _ => None,
                })
        });
        let owner = db.instances.get(id).owner();
        let at = match (origin, owner) {
            (Some(at), _) => Some(at),
            (None, Some(owner)) => {
                let file = db.def(owner).file;
                Some((file, assigned.unwrap_or(db.def(owner).name_span)))
            }
            (None, None) => None,
        };
        let ty = crate::sema::display::show(db, local.ty);
        let diagnostic = match at {
            Some((file, span)) => Diagnostic::sema(file, span, SemaErrorKind::ComptimeOnlyAtRunTime { ty }),
            None => Diagnostic::internal(None, "a comptime-only value is held by a body of no item"),
        };
        if !program.diagnostics.contains(&diagnostic) {
            program.diagnostics.push(diagnostic);
        }
        return;
    }
}

/// How much deeper than those of its chain's first instance the types of
/// an instance's arguments may nest (spec 12.8).
pub const DEPTH_LIMIT: usize = 64;

/// How many times an instance may be nested in instances of its own item
/// along its chain (spec 12.8).
pub const CHAIN_LIMIT: usize = 512;

/// The chain a generic instance belongs to: the use in code without
/// generic arguments that started it, and how deeply the argument types of
/// the instance made there nest.
#[derive(Clone, Copy, Debug)]
struct Start {
    at: Option<(FileId, Span)>,
    depth: usize,
}

/// Whether the instance `id`, of the chain `start`, passes the limits on
/// generic growth; if so, it is reported at the use that started the chain.
/// `parents` holds the generic instance that first used each one.
fn grows_past_limits(
    db: &mut Db,
    id: InstanceId,
    start: Start,
    parents: &IdMap<InstanceId, InstanceId>,
    program: &mut Program,
) -> bool {
    // Glue has no name of its own to report; the instances it uses carry
    // its chain on, and are measured themselves.
    let Some(owner) = db.instances.get(id).owner() else { return false };
    let deeper = arg_depth(db, id) > (start.depth + DEPTH_LIMIT);
    if !deeper {
        let mut nested = 0;
        let mut at = id;
        while let Some(&parent) = parents.get(&at) {
            if db.instances.get(parent).owner() == Some(owner) {
                nested += 1;
            }
            at = parent;
        }
        if nested <= CHAIN_LIMIT {
            return false;
        }
    }
    let name = crate::sema::display::def_name(db, owner);
    let kind = match deeper {
        true => SemaErrorKind::EndlessInstances { name, limit: DEPTH_LIMIT },
        false => SemaErrorKind::EndlessInstanceChain { name, limit: CHAIN_LIMIT },
    };
    // A chain starts at a use in an instance that is not generic, which is
    // never glue, so it has a file.
    let diagnostic = match start.at {
        Some((file, span)) => Diagnostic::sema(file, span, kind),
        None => Diagnostic::internal(None, "a chain of generic instances starts at no use"),
    };
    if !program.diagnostics.contains(&diagnostic) {
        program.diagnostics.push(diagnostic);
    }
    true
}

/// Whether the instance `id`, made by the use at `at`, can be lowered. Its
/// problems, if any, go to the program's diagnostics: a failed `where` at
/// `origin`, the use in code without generic arguments that gave the
/// instance its arguments, and the rest at `at`.
fn accept(
    db: &mut Db,
    id: InstanceId,
    at: Option<(FileId, Span)>,
    origin: Option<(FileId, Span)>,
    program: &mut Program,
) -> bool {
    let problems = instance::check(db, id, origin);
    let mut add = |diagnostic: Diagnostic| {
        if !program.diagnostics.contains(&diagnostic) {
            program.diagnostics.push(diagnostic);
        }
    };
    let ok = problems.at_use.is_none() && problems.inside.is_empty();
    if let Some(failed) = problems.at_use {
        add(failed);
    }
    if !problems.inside.is_empty() {
        for diagnostic in problems.inside {
            add(diagnostic);
        }
        if let Some((file, span)) = at {
            let instance = instance::show(db, id);
            add(Diagnostic::sema(
                file,
                span,
                SemaErrorKind::InstantiatedHere { instance },
            ));
        }
    }
    ok
}

/// The roots of a package: every function with a body and no generic
/// parameters, its own, its impl's, or a trait's `Self`, that runs at run
/// time (`items::runs_at_compile_time`).
pub fn roots(db: &mut Db, package: PackageId) -> Vec<InstanceId> {
    let defs = db.package_items(package).defs.clone();
    let mut roots = Vec::new();
    for def in defs {
        let kind = db.def(def).kind;
        let is_root = (kind == DefKind::Fn)
            && has_body(db, def)
            && items::identity_args(db, def).is_empty()
            && !items::runs_at_compile_time(db, def);
        if is_root {
            roots.push(db.instances.intern(Instance::plain(def)));
        }
    }
    roots
}

/// How deeply the types among the instance's arguments nest: 1 for `int`,
/// 2 for `&int`. Glue's argument is its type.
fn arg_depth(db: &mut Db, id: InstanceId) -> usize {
    let instance = db.instances.get(id);
    if let Item::Glue(_, ty) = instance.item {
        return db.types.nesting(ty);
    }
    let args = instance.args;
    (0..args.len())
        .filter_map(|i| match db.types.at(args, i) {
            Arg::Ty(ty) => Some(db.types.nesting(ty)),
            Arg::Value(_) => None,
        })
        .max()
        .unwrap_or(0)
}

/// What the two reference types `from` and `to` point at, when both are
/// references.
fn pointees(db: &Db, from: TyId, to: TyId) -> Option<(TyId, TyId)> {
    match (db.types.kind(from), db.types.kind(to)) {
        (TyKind::Ref { to: from, .. }, TyKind::Ref { to, .. }) => Some((from, to)),
        _ => None,
    }
}

/// The bases of the places an rvalue reads or borrows.
fn operand_bases(value: &Rvalue) -> Vec<Base> {
    let mut bases: Vec<Base> = value.named_place().map(|place| place.base).into_iter().collect();
    value.for_each_operand(|operand| {
        if let Some(place) = operand.place() {
            bases.push(place.base);
        }
    });
    bases
}

/// How `id` runs, and its definition, when it is a `#[native]` or
/// `#[syscall]` function, which a library or the runtime supplies: it has no
/// body to compile, and a call of it becomes a VM import or a `SYSCALL`
/// linked by its definition's path (`items::path`).
pub fn foreign(db: &mut Db, id: InstanceId) -> Option<(ForeignKind, DefId)> {
    match db.instances.get(id).item {
        Item::Def(def) if db.def(def).kind == DefKind::Fn => db.fn_sig(def).attrs.foreign.map(|kind| (kind, def)),
        _ => None,
    }
}

/// Whether `id` is a `#[native]` or `#[syscall]` function.
pub fn is_foreign(db: &mut Db, id: InstanceId) -> bool {
    foreign(db, id).is_some()
}

/// Whether the function or constant `def` is written with a body: a
/// function's block, or a constant's value.
pub(crate) fn has_body(db: &mut Db, def: DefId) -> bool {
    let data = db.def(def).clone();
    let Some(item) = data.item else { return false };
    let parsed = db.file_ast(data.file);
    match &parsed.ast[item].kind {
        crate::syntax::ast::ItemKind::Fn(decl) => decl.body.is_some(),
        crate::syntax::ast::ItemKind::Const(decl) => decl.value.is_some(),
        _ => false,
    }
}
