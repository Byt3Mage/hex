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
//! A program also needs the `TypeInfo` of every type a body names with
//! `@typeinfo`, as that body's module sees it, and of every type behind a
//! vtable, as any code sees it (`Viewer::Everywhere`), since the vtable
//! points at it. The descriptions of the types these mention are found
//! when they are built (`reflect::Reflection`); a description that would
//! reach past the limits of `reflect::past_limit` is reported at the use that
//! needs it, or at the use that started its body's chain.

use std::collections::hash_map::Entry;

use crate::fx::{HashMap, HashSet};

use super::{
    instance::{self, Instance, InstanceId, Item},
    operand::Operand,
    place::Base,
    stmt::{Callee, Rvalue, Stmt},
    types,
    vtable::{self, Vtable, Word},
};
use crate::{
    db::{Db, Unchecked},
    diagnostics::Diagnostic,
    index::IdMap,
    reflect::Viewer,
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
    /// Every type whose `TypeInfo` is used, with who sees it, in the order
    /// they were found.
    pub infos: Vec<(TyId, Viewer)>,
    /// The problems of instances that cannot be lowered: a `where`
    /// predicate that fails at the use that makes the instance, and the
    /// errors of an instance checked for its own arguments, each where it
    /// is, followed by a note at that use.
    pub diagnostics: Vec<Diagnostic>,
}

/// Every instance, vtable and `TypeInfo` reachable from `roots`.
pub fn collect(db: &mut Db, roots: &[InstanceId]) -> Program {
    let mut program = Program::default();
    let mut seen: IdMap<InstanceId, ()> = IdMap::new();
    let mut vtables: HashMap<(TyId, TyId), usize> = HashMap::default();
    // The members of `program.infos`, for finding them without a search.
    let mut infos: HashSet<(TyId, Viewer)> = HashSet::default();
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
        let body = match db.checked_body(id) {
            Ok(body) => body,
            Err(Unchecked { erroneous: Some(body), .. }) => body,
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
        let generic = !db.instances.get(id).args.is_empty();
        let start = if generic { starts.get(&id).copied() } else { None };
        let origin = start.and_then(|start| start.at);
        let mut found: Vec<(InstanceId, Span)> = Vec::new();
        // A description is reported where its body's chain starts, or, in
        // code without generic arguments, where it is asked for.
        let mut describe = |db: &mut Db, info: (TyId, Viewer), span: Span, program: &mut Program| {
            if !infos.insert(info) {
                return;
            }
            program.infos.push(info);
            if let Some(past) = crate::reflect::past_limit(db, info.0, info.1) {
                let kind = past.error(db, info.0);
                let diagnostic = match origin.or(file.map(|file| (file, span))) {
                    Some((file, span)) => Diagnostic::sema(file, span, kind),
                    None => Diagnostic::internal(None, "a description is needed by no use"),
                };
                if !program.diagnostics.contains(&diagnostic) {
                    program.diagnostics.push(diagnostic);
                }
            }
        };
        for block in &body.blocks {
            for (stmt, &span) in block.stmts.iter().zip(&block.spans) {
                let Stmt::Assign(place, value) = stmt else { continue };
                for info in types::reflected_in(value) {
                    describe(db, info, span, &mut program);
                }
                for used in types::rvalue_instances(value) {
                    found.push((used, span));
                }
                for base in std::iter::once(place.base).chain(operand_bases(value)) {
                    if let Base::Const(id) = base {
                        found.push((id, span));
                    }
                }
                if let Rvalue::Coerce(Coercion::Ref { pointee: Pointee::ToAny, .. }, operand, any_ref) = value {
                    let from = types::operand_ty(db, &body, operand).expect("lowered operands are valid");
                    let (ty, any) = (pointee(db, from), pointee(db, *any_ref));
                    let mut pending = vtable::parts(db, any);
                    while let Some(part) = pending.pop() {
                        let Entry::Vacant(slot) = vtables.entry((ty, part)) else { continue };
                        let table = vtable::vtable(db, ty, part);
                        for word in table.words.iter() {
                            match *word {
                                Word::Method(method) => found.push((method, span)),
                                Word::Super(sup) => pending.push(sup),
                                // Kept as an internal error, which stops the
                                // compile.
                                Word::Unresolved => {}
                            }
                        }
                        describe(db, (ty, Viewer::Everywhere), span, &mut program);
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
    let owner = db.instances.get(id).owner();
    let deeper = arg_depth(db, id) > (start.depth + DEPTH_LIMIT);
    if !deeper {
        let mut nested = 0;
        let mut at = id;
        while let Some(&parent) = parents.get(&at) {
            if (owner.is_some()) && (db.instances.get(parent).owner() == owner) {
                nested += 1;
            }
            at = parent;
        }
        if nested <= CHAIN_LIMIT {
            return false;
        }
    }
    let name = owner
        .map(|def| crate::sema::display::def_name(db, def))
        .unwrap_or_default();
    let kind = match deeper {
        true => SemaErrorKind::EndlessInstances { name, limit: DEPTH_LIMIT },
        false => SemaErrorKind::EndlessInstanceChain { name, limit: CHAIN_LIMIT },
    };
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
/// parameters, its own, its impl's, or a trait's `Self`.
pub fn roots(db: &mut Db, package: PackageId) -> Vec<InstanceId> {
    let defs = db.package_items(package).defs.clone();
    let mut roots = Vec::new();
    for def in defs {
        let kind = db.def(def).kind;
        let is_root = (kind == DefKind::Fn) && has_body(db, def) && items::identity_args(db, def).is_empty();
        if is_root {
            roots.push(db.instances.intern(Instance::plain(def)));
        }
    }
    roots
}

/// How deeply the types among the instance's arguments nest: 1 for `int`,
/// 2 for `&int`.
fn arg_depth(db: &mut Db, id: InstanceId) -> usize {
    let args = db.instances.get(id).args;
    (0..args.len())
        .filter_map(|i| match db.types.at(args, i) {
            Arg::Ty(ty) => Some(db.types.nesting(ty)),
            Arg::Value(_) => None,
        })
        .max()
        .unwrap_or(0)
}

/// What a reference type points at.
fn pointee(db: &Db, ty: TyId) -> TyId {
    match db.types.kind(ty) {
        TyKind::Ref { to, .. } => to,
        _ => unreachable!("only references are converted to `&any`"),
    }
}

/// The bases of the places an rvalue reads or borrows.
fn operand_bases(value: &Rvalue) -> Vec<Base> {
    let mut operands: Vec<&Operand> = Vec::new();
    let mut bases: Vec<Base> = Vec::new();
    match value {
        Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(_, o, _) | Rvalue::Coerce(_, o, _) => operands.push(o),
        Rvalue::Repeat(o, _) | Rvalue::Variant { payload: o, .. } => operands.push(o),
        Rvalue::Binary(_, a, b) | Rvalue::Overflows(_, a, b) => operands.extend([a, b]),
        Rvalue::Aggregate(_, os) | Rvalue::Intrinsic(_, os) | Rvalue::Abstract(os) => operands.extend(os.iter()),
        Rvalue::Call(callee, os) => {
            if let Callee::Value(o) | Callee::Dynamic { object: o, .. } = callee {
                operands.push(o);
            }
            operands.extend(os.iter());
        }
        Rvalue::SubSlice { place, start, end, .. } => {
            operands.extend([start, end]);
            bases.push(place.base);
        }
        Rvalue::Ref { place, .. } | Rvalue::IsPresent(place) | Rvalue::VariantIndex(place) | Rvalue::Len(place) => {
            bases.push(place.base)
        }
        Rvalue::Null(_) => {}
    }
    bases.extend(operands.into_iter().filter_map(Operand::place).map(|place| place.base));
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
