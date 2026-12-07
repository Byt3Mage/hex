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
//! Generic code that uses itself with a larger type, as `f<T>` calling
//! `f<&T>` does, has no last instance: an instance whose argument types
//! nest more than `ARG_DEPTH_LIMIT` deep is reported at the use that makes
//! it, and not collected.
//!
//! Before an instance is lowered it is checked for its own arguments
//! (`instance::check`): its `where` predicates, and, for a body that is
//! checked per instance, that check and the values it computes at compile
//! time. An instance that fails is not lowered; its problems are reported
//! at the use that made it.
//!
//! A program also needs the `TypeInfo` of every type a body names with
//! `@typeinfo`, as that body's module sees it, and of every type behind a
//! vtable, as any code sees it (`Viewer::Everywhere`), since the vtable
//! points at it. The descriptions of the types these mention are found
//! when they are built (`reflect::Reflection`).

use std::collections::{HashMap, hash_map::Entry};

use super::{
    instance::{self, Instance, InstanceId, Item},
    operand::Operand,
    place::Base,
    stmt::{Callee, Rvalue, Stmt},
    types,
    vtable::{self, Vtable, Word},
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    index::IdMap,
    reflect::Viewer,
    resolve::{DefId, DefKind, PackageId},
    sema::{
        coerce::{Coercion, Pointee},
        errors::SemaErrorKind,
        items,
        tables::attributes::ForeignKind,
        ty::{Arg, Fold, List, TyId, TyKind, Types, fold_kind},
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
    let mut vtables: HashMap<(TyId, TyId), usize> = HashMap::new();
    for &root in roots {
        if seen.insert(root, ()).is_none() && accept(db, root, None, &mut program) {
            program.instances.push(root);
        }
    }
    let mut next = 0;
    while next < program.instances.len() {
        let id = program.instances[next];
        let body = db.mir_body(id);
        next += 1;
        let file = db.instances.get(id).owner().map(|def| db.def(def).file);
        let mut found: Vec<(InstanceId, Span)> = Vec::new();
        for info in types::reflected(&body) {
            if !program.infos.contains(&info) {
                program.infos.push(info);
            }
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
                            }
                        }
                        if !program.infos.contains(&(ty, Viewer::Everywhere)) {
                            program.infos.push((ty, Viewer::Everywhere));
                        }
                        slot.insert(program.vtables.len());
                        program.vtables.push(table);
                    }
                }
            }
        }
        for (used, span) in found {
            let at = file.map(|file| (file, span));
            if !is_foreign(db, used) && seen.insert(used, ()).is_none() && accept(db, used, at, &mut program) {
                program.instances.push(used);
            }
        }
    }
    program
}

/// How deeply the types of one instance's arguments may nest. Deeper ones
/// come from generic code that uses itself with a larger type, as `f<T>`
/// calling `f<&T>` does, whose instances never end.
const ARG_DEPTH_LIMIT: usize = 64;

/// Whether the instance `id`, made by the use at `at`, can be lowered. Its
/// problems, if any, go to the program's diagnostics.
fn accept(db: &mut Db, id: InstanceId, at: Option<(FileId, Span)>, program: &mut Program) -> bool {
    if let Some((file, span)) = at
        && arg_depth(db, id) > ARG_DEPTH_LIMIT
    {
        let name = db
            .instances
            .get(id)
            .owner()
            .map(|def| crate::sema::display::def_name(db, def))
            .unwrap_or_default();
        let diagnostic = Diagnostic::sema(
            file,
            span,
            SemaErrorKind::EndlessInstances { name, limit: ARG_DEPTH_LIMIT },
        );
        if !program.diagnostics.contains(&diagnostic) {
            program.diagnostics.push(diagnostic);
        }
        return false;
    }
    let problems = instance::check(db, id, at);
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
            roots.push(
                db.instances
                    .intern(Instance { item: Item::Def(def), args: List::EMPTY }),
            );
        }
    }
    roots
}

/// How deeply the types among the instance's arguments nest: 1 for `int`,
/// 2 for `&int`.
fn arg_depth(db: &mut Db, id: InstanceId) -> usize {
    let args = db.instances.get(id).args;
    let mut depth = Depth { types: &mut db.types, current: 0, deepest: 0 };
    for i in 0..args.len() {
        if let Arg::Ty(ty) = depth.types.at(args, i) {
            depth.fold_ty(ty);
        }
    }
    depth.deepest
}

/// The fold that measures how deeply a type nests. It never goes deeper
/// than an accepted instance's types plus the one level a use adds.
struct Depth<'t> {
    types: &'t mut Types,
    current: usize,
    deepest: usize,
}

impl Fold for Depth<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        self.current += 1;
        self.deepest = self.deepest.max(self.current);
        let kind = self.types.kind(ty);
        fold_kind(kind, self);
        self.current -= 1;
        ty
    }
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
        Rvalue::Aggregate(_, os) | Rvalue::Intrinsic(_, os) => operands.extend(os.iter()),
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

fn has_body(db: &mut Db, def: DefId) -> bool {
    let data = db.def(def).clone();
    let parsed = db.file_ast(data.file);
    match &parsed.ast[data.item.expect("functions are items")].kind {
        crate::syntax::ast::ItemKind::Fn(decl) => decl.body.is_some(),
        _ => false,
    }
}
