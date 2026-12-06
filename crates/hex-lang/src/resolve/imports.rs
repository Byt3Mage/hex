//! Import resolution for one package. Starting from each module's declared
//! items, `use` paths are resolved repeatedly until no import can make
//! progress; an import is deferred while a name on its path may still be
//! bound by another unresolved import. The result is a `DefMap`: the full
//! scope of every module, with visibility checked.
//!
//! A `use` path starts with `package`, `super` (`super::super` climbing
//! further), or a name looked up from the importing module: its items and
//! imports, then the package's dependencies, then the prelude. A path into
//! another package reads that package's `DefMap`, so its `pub use`
//! re-exports are seen; dependencies form no cycle, so it is complete.

use std::{
    collections::{HashMap, hash_map::Entry},
    rc::Rc,
};

use super::{
    DefId, DefKind, Import, PackageId, PackageItems, ResolveErrorKind,
    body::{PathRoot, PathRoots},
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    source::FileId,
    syntax::{
        ast::{Ident, Visibility},
        span::Span,
        symbol::Symbol,
    },
};

/// One name in a module's scope: a declared item or a resolved import.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binding {
    pub def: DefId,
    /// The visibility of the name in this module, which for an import is the
    /// visibility of the `use`.
    pub vis: Visibility,
    pub file: FileId,
    pub span: Span,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModuleScope {
    pub names: HashMap<Symbol, Binding>,
}

/// Every module scope of one package, with imports resolved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefMap {
    pub package: PackageId,
    pub modules: HashMap<DefId, ModuleScope>,
    pub diagnostics: Vec<Diagnostic>,
}

enum Step {
    Done(DefId),
    /// A name on the path may still be bound by an unresolved import.
    Deferred,
    Failed(Span, ResolveErrorKind),
}

pub(crate) fn def_map(db: &mut Db, package: PackageId) -> Rc<DefMap> {
    let items = db.package_items(package);
    let mut modules: HashMap<DefId, ModuleScope> = HashMap::new();
    let mut pending: Vec<Import> = Vec::new();
    for (&module, data) in &items.modules {
        let mut scope = ModuleScope::default();
        for (&name, &def) in &data.items {
            let info = db.def(def);
            scope.names.insert(
                name,
                Binding {
                    def,
                    vis: info.vis,
                    file: info.decl_file,
                    span: info.name_span,
                },
            );
        }
        modules.insert(module, scope);
        pending.extend(data.imports.iter().cloned());
    }
    pending.sort_by_key(|import| (import.file, import.path[0].span.start));

    let deps = dependencies(db, package);
    let roots = PathRoots::new(db);
    let core = db.core_package();
    let prelude = (package != core).then(|| (db.def_map(core), db.package_items(core).root));
    let mut resolver = ImportResolver {
        db,
        items,
        modules,
        deps,
        roots,
        prelude,
        diagnostics: Vec::new(),
    };
    loop {
        let mut progress = false;
        let mut index = 0;
        while index < pending.len() {
            match resolver.resolve(&pending, &pending[index], false) {
                Step::Deferred => index += 1,
                step => {
                    let import = pending.remove(index);
                    resolver.finish(&import, step);
                    progress = true;
                }
            }
        }
        if !progress {
            break;
        }
    }
    for import in &pending {
        let step = resolver.resolve(&pending, import, true);
        resolver.finish(import, step);
    }
    resolver.check_dependency_names();
    Rc::new(DefMap {
        package,
        modules: resolver.modules,
        diagnostics: resolver.diagnostics,
    })
}

struct ImportResolver<'db> {
    db: &'db mut Db,
    items: Rc<PackageItems>,
    modules: HashMap<DefId, ModuleScope>,
    /// The package's dependencies by name, each as its root module.
    deps: Vec<(Symbol, DefId)>,
    roots: PathRoots,
    /// The import scopes of `core` and its root, for a package other than
    /// `core`.
    prelude: Option<(Rc<DefMap>, DefId)>,
    diagnostics: Vec<Diagnostic>,
}

/// The packages `package` can name, by name, each as its root module.
pub(crate) fn dependencies(db: &mut Db, package: PackageId) -> Vec<(Symbol, DefId)> {
    db.visible_packages(package)
        .into_iter()
        .map(|dep| (db.package(dep).name, db.package_items(dep).root))
        .collect()
}

impl ImportResolver<'_> {
    fn text(&self, symbol: Symbol) -> String {
        self.db.name(symbol).to_string()
    }

    fn finish(&mut self, import: &Import, step: Step) {
        match step {
            Step::Done(def) => {
                let bound = import.bound();
                let scope = self.modules.get_mut(&import.module).expect("every module has a scope");
                match scope.names.entry(bound.name) {
                    Entry::Vacant(slot) => {
                        slot.insert(Binding {
                            def,
                            vis: import.vis,
                            file: import.file,
                            span: bound.span,
                        });
                    }
                    // Naming what the module already has under that name
                    // only widens the name's visibility, as `pub use
                    // package::physics;` does for a file module at the root.
                    Entry::Occupied(mut slot) if slot.get().def == def => {
                        if wider(import.vis, slot.get().vis) {
                            slot.get_mut().vis = import.vis;
                        }
                    }
                    Entry::Occupied(_) => {
                        let name = self.db.name(bound.name).to_string();
                        let kind = ResolveErrorKind::Duplicate { name };
                        self.diagnostics
                            .push(Diagnostic::resolve(import.file, bound.span, kind));
                    }
                }
            }
            Step::Failed(span, kind) => self.diagnostics.push(Diagnostic::resolve(import.file, span, kind)),
            Step::Deferred => unreachable!("deferred imports are retried, never finished"),
        }
    }

    /// True if an import still pending in `module` would bind `name`.
    fn may_bind(pending: &[Import], module: DefId, name: Symbol) -> bool {
        pending
            .iter()
            .any(|import| (import.module == module) && (import.bound().name == name))
    }

    /// Reports every name declared or imported in a module of this package
    /// that is also the name of a dependency.
    fn check_dependency_names(&mut self) {
        let mut found: Vec<(FileId, Span, String)> = Vec::new();
        for scope in self.modules.values() {
            for (&name, binding) in &scope.names {
                if self.deps.iter().any(|(dep, _)| *dep == name) {
                    found.push((binding.file, binding.span, self.text(name)));
                }
            }
        }
        found.sort_by_key(|(file, span, _)| (*file, span.start));
        for (file, span, name) in found {
            self.diagnostics.push(Diagnostic::resolve(
                file,
                span,
                ResolveErrorKind::DependencyName { name },
            ));
        }
    }

    /// Resolves one import against the names known so far. With `last` set, a
    /// name that is still missing is an error rather than a reason to wait.
    fn resolve(&mut self, pending: &[Import], import: &Import, last: bool) -> Step {
        let first = import.path[0];
        // `package` and `super` start the path, `super` as often as it
        // climbs; any other first segment is looked up from the module.
        let (mut current, mut rest) = match self.roots.of(first.name) {
            Some(PathRoot::Package) => (self.items.root, &import.path[1..]),
            Some(PathRoot::Super) => {
                let mut module = import.module;
                let mut climbs = 0;
                for segment in &import.path {
                    if self.roots.of(segment.name) != Some(PathRoot::Super) {
                        break;
                    }
                    match self.db.def(module).parent {
                        Some(parent) => module = parent,
                        None => return Step::Failed(segment.span, ResolveErrorKind::SuperAtRoot),
                    }
                    climbs += 1;
                }
                (module, &import.path[climbs..])
            }
            None => match self.lookup(pending, import.module, first, last) {
                Ok(def) => (def, &import.path[1..]),
                Err(step) => return step,
            },
        };
        let mut previous = match import.path.len() - rest.len() {
            0 => first,
            used => import.path[used - 1],
        };
        while let Some((&segment, tail)) = rest.split_first() {
            if let Some(root) = self.roots.of(segment.name) {
                let kind = ResolveErrorKind::PathRootInside { name: root.text() };
                return Step::Failed(segment.span, kind);
            }
            match self.member(pending, current, previous, segment, import.module, last) {
                Ok(def) => current = def,
                Err(step) => return step,
            }
            previous = segment;
            rest = tail;
        }
        Step::Done(current)
    }

    /// The first segment `name` of a path in `module`: a name in the
    /// module's scope, then a dependency, then a name of the prelude.
    fn lookup(&mut self, pending: &[Import], module: DefId, name: Ident, last: bool) -> Result<DefId, Step> {
        if let Some(binding) = self.modules[&module].names.get(&name.name) {
            return Ok(binding.def);
        }
        if !last && Self::may_bind(pending, module, name.name) {
            return Err(Step::Deferred);
        }
        if let Some(&(_, root)) = self.deps.iter().find(|(dep, _)| *dep == name.name) {
            return Ok(root);
        }
        if let Some((prelude, root)) = &self.prelude
            && let Some(binding) = prelude.modules[root].names.get(&name.name)
            && binding.vis == Visibility::Pub
        {
            return Ok(binding.def);
        }
        let text = self.text(name.name);
        Err(Step::Failed(
            name.span,
            ResolveErrorKind::UnresolvedImport { name: text },
        ))
    }

    /// Looks up `segment` inside the module `current`, which `previous` named.
    fn member(
        &mut self,
        pending: &[Import],
        current: DefId,
        previous: Ident,
        segment: Ident,
        from: DefId,
        last: bool,
    ) -> Result<DefId, Step> {
        let info = self.db.def(current).clone();
        if info.kind != DefKind::Module {
            let name = self.text(previous.name);
            return Err(Step::Failed(previous.span, ResolveErrorKind::NotAModule { name }));
        }
        let not_found = |this: &Self| {
            Step::Failed(
                segment.span,
                ResolveErrorKind::NotInModule {
                    name: this.text(segment.name),
                    module: this.text(previous.name),
                },
            )
        };
        // Another package's scopes are complete; this package's may still
        // be waiting for an import.
        let binding = match info.package == self.items.package {
            true => self.modules[&current].names.get(&segment.name).copied(),
            false => self.db.def_map(info.package).modules[&current]
                .names
                .get(&segment.name)
                .copied(),
        };
        match binding {
            Some(binding) if visible(self.db, binding.vis, current, from) => Ok(binding.def),
            Some(_) => Err(Step::Failed(
                segment.span,
                ResolveErrorKind::Private { name: self.text(segment.name) },
            )),
            None if (info.package == self.items.package) && !last && Self::may_bind(pending, current, segment.name) => {
                Err(Step::Deferred)
            }
            None => Err(not_found(self)),
        }
    }
}

/// Whether a name with visibility `vis` in module `owner` can be used from
/// module `from` (section 4.3 of the language definition). Private names
/// are visible in their module and every module nested in it, `pub(super)`
/// ones in the parent's, and `pub(package)` ones in the whole package. A
/// `pub` name is visible wherever its module is, which the path to it
/// checks, segment by segment.
pub(crate) fn visible(db: &Db, vis: Visibility, owner: DefId, from: DefId) -> bool {
    let same_package = db.def(owner).package == db.def(from).package;
    match vis {
        Visibility::Pub => true,
        Visibility::PubPackage => same_package,
        Visibility::PubSuper => same_package && within(db, db.def(owner).parent.unwrap_or(owner), from),
        Visibility::Private => same_package && within(db, owner, from),
    }
}

/// Whether `a` makes a name visible in more places than `b`.
fn wider(a: Visibility, b: Visibility) -> bool {
    let rank = |vis: Visibility| match vis {
        Visibility::Private => 0,
        Visibility::PubSuper => 1,
        Visibility::PubPackage => 2,
        Visibility::Pub => 3,
    };
    rank(a) > rank(b)
}

/// Whether the module `from` is `module` or nested inside it.
fn within(db: &Db, module: DefId, from: DefId) -> bool {
    let mut current = Some(from);
    while let Some(here) = current {
        if here == module {
            return true;
        }
        current = db.def(here).parent;
    }
    false
}
