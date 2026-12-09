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

use crate::fx::HashMap;
use std::{collections::hash_map::Entry, rc::Rc};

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

/// How far resolving an import got.
enum Step {
    Done(DefId),
    /// A name on the path may still be bound by an unresolved import.
    Deferred,
    Failed(Diagnostic),
}

pub(crate) fn def_map(db: &mut Db, package: PackageId) -> Rc<DefMap> {
    let items = db.package_items(package);
    let mut modules: HashMap<DefId, ModuleScope> = HashMap::default();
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
            match resolver.resolve(&pending, &pending[index]) {
                Step::Deferred => index += 1,
                Step::Done(def) => {
                    let import = pending.remove(index);
                    resolver.bind(&import, def);
                    progress = true;
                }
                Step::Failed(diagnostic) => {
                    pending.remove(index);
                    resolver.diagnostics.push(diagnostic);
                    progress = true;
                }
            }
        }
        if !progress {
            break;
        }
    }
    // What is left waits on itself, as two imports naming each other do:
    // resolved as if nothing were pending, a name still missing is an
    // error, and none can wait.
    for import in &pending {
        match resolver.resolve(&[], import) {
            Step::Done(def) => resolver.bind(import, def),
            Step::Failed(diagnostic) => resolver.diagnostics.push(diagnostic),
            Step::Deferred => {
                let at = Some((import.file, import.bound().span));
                let what = "an import waits on another when none is pending";
                resolver.diagnostics.push(Diagnostic::internal(at, what));
            }
        }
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

    /// The error `kind` at `span` in `import`'s file.
    fn failed(import: &Import, span: Span, kind: ResolveErrorKind) -> Step {
        Step::Failed(Diagnostic::resolve(import.file, span, kind))
    }

    /// The internal error of a module of `import`'s path without a scope:
    /// every module has one.
    fn no_scope(import: &Import, span: Span) -> Diagnostic {
        Diagnostic::internal(Some((import.file, span)), "a module has no scope")
    }

    /// Binds the name `import` brings into its module to `def`.
    fn bind(&mut self, import: &Import, def: DefId) {
        let bound = import.bound();
        let Some(scope) = self.modules.get_mut(&import.module) else {
            self.diagnostics.push(Self::no_scope(import, bound.span));
            return;
        };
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

    /// Resolves one import against the names known so far. A name that is
    /// missing waits while an import in `pending` may still bind it, and is
    /// an error otherwise.
    fn resolve(&mut self, pending: &[Import], import: &Import) -> Step {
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
                        None => return Self::failed(import, segment.span, ResolveErrorKind::SuperAtRoot),
                    }
                    climbs += 1;
                }
                (module, &import.path[climbs..])
            }
            None => match self.lookup(pending, import, first) {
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
                return Self::failed(import, segment.span, kind);
            }
            match self.member(pending, import, current, previous, segment) {
                Ok(def) => current = def,
                Err(step) => return step,
            }
            previous = segment;
            rest = tail;
        }
        Step::Done(current)
    }

    /// The first segment `name` of `import`'s path: a name in the scope of
    /// its module, then a dependency, then a name of the prelude.
    fn lookup(&mut self, pending: &[Import], import: &Import, name: Ident) -> Result<DefId, Step> {
        let module = import.module;
        let Some(scope) = self.modules.get(&module) else {
            return Err(Step::Failed(Self::no_scope(import, name.span)));
        };
        if let Some(binding) = scope.names.get(&name.name) {
            return Ok(binding.def);
        }
        if Self::may_bind(pending, module, name.name) {
            return Err(Step::Deferred);
        }
        if let Some(&(_, root)) = self.deps.iter().find(|(dep, _)| *dep == name.name) {
            return Ok(root);
        }
        if let Some((prelude, root)) = &self.prelude
            && let Some(binding) = prelude.modules.get(root).and_then(|scope| scope.names.get(&name.name))
            && binding.vis == Visibility::Pub
        {
            return Ok(binding.def);
        }
        let text = self.text(name.name);
        Err(Self::failed(
            import,
            name.span,
            ResolveErrorKind::UnresolvedImport { name: text },
        ))
    }

    /// Looks up `segment` of `import`'s path inside the module `current`,
    /// which `previous` named.
    fn member(
        &mut self,
        pending: &[Import],
        import: &Import,
        current: DefId,
        previous: Ident,
        segment: Ident,
    ) -> Result<DefId, Step> {
        let info = self.db.def(current).clone();
        if info.kind != DefKind::Module {
            let name = self.text(previous.name);
            return Err(Self::failed(
                import,
                previous.span,
                ResolveErrorKind::NotAModule { name },
            ));
        }
        // Another package's scopes are complete; this package's may still
        // be waiting for an import.
        let ours = info.package == self.items.package;
        let scope = match ours {
            true => self
                .modules
                .get(&current)
                .map(|scope| scope.names.get(&segment.name).copied()),
            false => self
                .db
                .def_map(info.package)
                .modules
                .get(&current)
                .map(|scope| scope.names.get(&segment.name).copied()),
        };
        let Some(binding) = scope else { return Err(Step::Failed(Self::no_scope(import, segment.span))) };
        match binding {
            Some(binding) if visible(self.db, binding.vis, current, import.module) => Ok(binding.def),
            Some(_) => {
                let kind = ResolveErrorKind::Private { name: self.text(segment.name) };
                Err(Self::failed(import, segment.span, kind))
            }
            None if ours && Self::may_bind(pending, current, segment.name) => Err(Step::Deferred),
            None => {
                let kind = ResolveErrorKind::NotInModule {
                    name: self.text(segment.name),
                    module: self.text(previous.name),
                };
                Err(Self::failed(import, segment.span, kind))
            }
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
