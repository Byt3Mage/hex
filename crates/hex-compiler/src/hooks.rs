//! What a program begins with and falls back on: its start function, its global
//! allocator, and its trap handler (spec 14.5).
//!
//! `check` looks at the hooks that one package declares. `Db::program` finds the
//! ones that a whole program uses, and what its start function calls.
//!
//! # How to add a hook
//!
//! Add its attribute to `resolve::attrs`, a variant to `Hook`, and what it must be
//! to `check`.

use hex_syntax::list::List;
use thiserror::Error;

use crate::{
    bodies::tree::FnRef,
    db::Db,
    diagnostics::{Diagnostic, DiagnosticKind},
    resolve::{DefId, DefKind, PackageId, Vis},
    types::{
        check, closures,
        items::{ConstKind, ParamKind},
        subst::{Fit, Match},
        traits,
        ty::{Arg, TraitRef, TyId, TyKind},
    },
};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Hook {
    Allocator,
    TrapHandler,
    Start,
}

impl Hook {
    const ALL: [Hook; 3] = [Hook::Allocator, Hook::TrapHandler, Hook::Start];

    /// The attribute that declares it.
    fn attr(self) -> &'static str {
        match self {
            Hook::Allocator => "global_allocator",
            Hook::TrapHandler => "trap_handler",
            Hook::Start => "start",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum HookErrorKind {
    #[error("the package declares `{hook}` twice")]
    Twice { hook: &'static str },
    #[error("the global allocator is of the type `{ty}`, which does not implement `{bound}`")]
    NotAnAllocator { ty: String, bound: &'static str },
    #[error("a trap handler is a `fn(info: &TrapInfo): never`, and this is a `{found}`")]
    NotAHandler { found: String },
    #[error("a start function is a `fn(stack: *usize, main: fn(...): ...): never`, and this is a `{found}`")]
    NotAStart { found: String },
    #[error(
        "`{first}` and `{second}` both declare `{hook}`, and neither depends on the other; the program \
         must declare its own"
    )]
    NoneWins {
        hook: &'static str,
        first: String,
        second: String,
    },
    #[error("the program has no `main`, which is a `pub fn` in its root file")]
    NoMain,
    #[error("`main` must be `pub`")]
    MainNotPub,
    #[error("no package of the program has a start function to call `main`; `std` has one")]
    NoStart,
    #[error("the start function `{start}` calls a `{expected}`, and `main` is a `{found}`")]
    MainDiffers {
        start: String,
        expected: String,
        found: String,
    },
}

/// What the parts of a program that nothing in it calls are.
#[derive(Clone, Copy, Debug)]
pub struct Program {
    pub package: PackageId,
    /// The static that `Global` passes its requests to
    pub allocator: Option<DefId>,
    pub trap_handler: Option<DefId>,
    /// `None` for a program with an entry point of its own
    pub start: Option<Start>,
}

/// The start function, for the type that `main` has.
#[derive(Clone, Copy, Debug)]
pub struct Start {
    pub function: FnRef,
    pub main: DefId,
}

impl Db {
    /// What the program that `package` is the root of has. The errors are only
    /// those in how its packages fit together.
    pub fn program(&mut self, package: PackageId) -> Result<Program, Vec<Diagnostic>> {
        let mut errors = Vec::new();
        let packages = self.packages_of(package);
        let mut found = [None; 3];
        for (slot, hook) in found.iter_mut().zip(Hook::ALL) {
            match self.chosen(&packages, hook) {
                Ok(def) => *slot = def,
                Err(kind) => errors.push(self.at_root(package, kind)),
            }
        }
        let [allocator, trap_handler, start] = found;
        let start = match self.started(package, start) {
            Ok(start) => start,
            Err(more) => {
                errors.extend(more);
                None
            }
        };
        match errors.is_empty() {
            true => Ok(Program { package, allocator, trap_handler, start }),
            false => Err(errors),
        }
    }

    /// The hook of the package that depends on all others that declare one.
    fn chosen(&mut self, packages: &[PackageId], hook: Hook) -> Result<Option<DefId>, HookErrorKind> {
        let declared: Vec<(PackageId, DefId)> = packages
            .iter()
            .filter_map(|&package| Some((package, declared(self, package, hook).first().copied()?)))
            .collect();
        let wins = |&(own, _): &(PackageId, DefId)| declared.iter().all(|&(other, _)| self.depends_on(own, other));
        match declared.iter().find(|own| wins(own)) {
            Some(&(_, def)) => Ok(Some(def)),
            None if declared.is_empty() => Ok(None),
            None => {
                let name = |index: usize| self.text(self.package(declared[index].0).name).to_string();
                Err(HookErrorKind::NoneWins { hook: hook.attr(), first: name(0), second: name(1) })
            }
        }
    }

    /// The start function `start` with the `main` of `package`. It is checked as
    /// a call of it there would be.
    fn started(&mut self, package: PackageId, start: Option<DefId>) -> Result<Option<Start>, Vec<Diagnostic>> {
        let root = self.package_items(package).root;
        let name = self.interner.intern("main");
        let main = self.module_scope(root).names.get(&name).copied();
        let main = main.filter(|binding| self.def(binding.def).kind == DefKind::Fn);
        let (main, start) = match (main, start) {
            (None, None) => return Ok(None),
            (None, Some(_)) => return Err(vec![self.at_root(package, HookErrorKind::NoMain)]),
            (Some(main), None) => return Err(vec![error(self, main.def, HookErrorKind::NoStart)]),
            (Some(main), Some(start)) => (main, start),
        };
        if main.vis != Vis::Pub {
            return Err(vec![error(self, main.def, HookErrorKind::MainNotPub)]);
        }
        let main = main.def;
        let expected = self.signature(start).params[1];
        let differs = |this: &mut Db| {
            let found = this.show_fn(main);
            let kind = HookErrorKind::MainDiffers {
                start: this.path(start),
                expected: this.show(expected),
                found,
            };
            vec![error(this, main, kind)]
        };
        if !self.generics(main).params.is_empty() {
            return Err(differs(self));
        }
        let own = closures::declared_pointer(self, None, main, List::EMPTY);
        let count = self.generics(start).params.len();
        let mut matched = Match::binding(&mut self.types, start, count);
        let fit = matched.ty(expected, own);
        let bound: Option<Vec<Arg>> = matched.bound.into_iter().collect();
        let Some(args) = bound.filter(|_| fit == Fit::Yes) else { return Err(differs(self)) };
        let args = self.types.list_of(&args);
        let errors = check::call(self, main, start, args);
        match errors.is_empty() {
            true => Ok(Some(Start { function: FnRef { def: start, args }, main })),
            false => Err(errors),
        }
    }

    /// `package` and all that it depends on.
    fn packages_of(&self, package: PackageId) -> Vec<PackageId> {
        let mut all = vec![package];
        let mut next = 0;
        while next < all.len() {
            for &dependency in &self.package(all[next]).deps {
                if !all.contains(&dependency) {
                    all.push(dependency);
                }
            }
            next += 1;
        }
        all
    }

    /// `kind`, for a program that has nothing to point at.
    fn at_root(&mut self, package: PackageId, kind: HookErrorKind) -> Diagnostic {
        let root = self.package_items(package).root;
        error(self, root, kind)
    }

    /// The type of the declared function `def`, as a message shows it.
    fn show_fn(&mut self, def: DefId) -> String {
        let signature = self.signature(def);
        let params = self.types.list_of(&signature.params);
        let ty = TyKind::Fn { marks: signature.marks, params, ret: signature.ret };
        let ty = self.types.intern(ty);
        self.show(ty)
    }
}

fn error(db: &mut Db, def: DefId, kind: HookErrorKind) -> Diagnostic {
    let file = db.def(def).file;
    let span = db.def_span(def);
    Diagnostic { file, span, kind: DiagnosticKind::Hook(kind) }
}

/// Every item of `package` that declares `hook`, in the order of the source.
fn declared(db: &mut Db, package: PackageId, hook: Hook) -> Vec<DefId> {
    let items = db.package_items(package);
    let kind = if hook == Hook::Allocator { DefKind::Static } else { DefKind::Fn };
    let mut found = Vec::new();
    for &def in &items.defs {
        if (db.def(def).kind == kind) && db.has_attr(def, hook.attr()) {
            found.push(def);
        }
    }
    found
}

/// What is wrong with the hooks that `package` declares.
pub(crate) fn check(db: &mut Db, package: PackageId) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for hook in Hook::ALL {
        for (index, def) in declared(db, package, hook).into_iter().enumerate() {
            let wrong = match (index, hook) {
                (0, Hook::Allocator) => allocator(db, def),
                (0, Hook::TrapHandler) => {
                    (!is_handler(db, def)).then(|| HookErrorKind::NotAHandler { found: db.show_fn(def) })
                }
                (0, Hook::Start) => (!is_start(db, def)).then(|| HookErrorKind::NotAStart { found: db.show_fn(def) }),
                _ => Some(HookErrorKind::Twice { hook: hook.attr() }),
            };
            if let Some(kind) = wrong {
                out.push(error(db, def, kind));
            }
        }
    }
    out
}

fn allocator(db: &mut Db, def: DefId) -> Option<HookErrorKind> {
    let ConstKind::Value { ty, .. } = db.const_item(def).kind else { return None };
    for bound in ["Allocator", "Sync"] {
        let Some(trait_def) = db.core_def(bound) else { continue };
        let goal = TraitRef {
            def: trait_def,
            args: List::EMPTY,
            fixed: List::EMPTY,
            is_signature: false,
        };
        if traits::satisfies(db, None, goal, ty) == Some(false) {
            return Some(HookErrorKind::NotAnAllocator { ty: db.show(ty), bound });
        }
    }
    None
}

/// Whether `def` is a safe function of Hexlang with no parameters known at
/// compile time but origins, and gives a `never`.
fn ends(db: &mut Db, def: DefId, generic: bool) -> bool {
    let signature = db.signature(def);
    let is_plain = !signature.marks.is_unsafe && signature.marks.abi.is_none() && db.has_default(def);
    is_plain && (db.types.kind(signature.ret) == TyKind::Never) && (generic || !has_type_params(db, def))
}

fn has_type_params(db: &mut Db, def: DefId) -> bool {
    let shapes = db.param_shapes(def);
    shapes.iter().any(|shape| !matches!(shape, ParamKind::Origin { .. }))
}

fn is_handler(db: &mut Db, def: DefId) -> bool {
    let &[info] = &db.signature(def).params[..] else { return false };
    let TyKind::Ref { mutable: false, to, .. } = db.types.kind(info) else { return false };
    let TyKind::Named { def: named, .. } = db.types.kind(to) else { return false };
    (db.core_name(named) == Some("TrapInfo")) && ends(db, def, false)
}

fn is_start(db: &mut Db, def: DefId) -> bool {
    let &[stack, main] = &db.signature(def).params[..] else { return false };
    let is_word = |db: &Db, ty: TyId| db.types.kind(ty) == TyKind::Size { signed: false };
    let is_stack = matches!(db.types.kind(stack), TyKind::Raw { mutable: false, to } if is_word(db, to));
    let is_main = matches!(db.types.kind(main), TyKind::Fn { marks, .. } if !marks.is_unsafe && marks.abi.is_none());
    is_stack && is_main && ends(db, def, true)
}
