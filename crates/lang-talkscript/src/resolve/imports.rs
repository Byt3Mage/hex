//! Import resolution for one package. Starting from each module's declared
//! items, `use` paths are resolved repeatedly until no import can make
//! progress; an import is deferred while a name on its path may still be
//! bound by another unresolved import. The result is a `DefMap`: the full
//! scope of every module, with visibility checked.

use std::{
    collections::{HashMap, hash_map::Entry},
    rc::Rc,
};

use super::{DefId, DefKind, Import, PackageId, PackageItems, ResolveErrorKind};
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

    let mut resolver = ImportResolver { db, items, modules, diagnostics: Vec::new() };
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
    diagnostics: Vec<Diagnostic>,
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

    /// Resolves one import against the names known so far. With `last` set, a
    /// name that is still missing is an error rather than a reason to wait.
    fn resolve(&mut self, pending: &[Import], import: &Import, last: bool) -> Step {
        let first = import.path[0];
        let root = self.items.root;
        let mut current = match self.modules[&root].names.get(&first.name) {
            Some(binding) => binding.def,
            None if !last && Self::may_bind(pending, root, first.name) => return Step::Deferred,
            None => match self.db.package_by_name(first.name) {
                Some(other) if other == self.items.package => root,
                Some(other) => self.db.package_items(other).root,
                None => {
                    let name = self.text(first.name);
                    return Step::Failed(first.span, ResolveErrorKind::UnresolvedImport { name });
                }
            },
        };
        let mut previous = first;
        for &segment in &import.path[1..] {
            match self.member(pending, current, previous, segment, import.module, last) {
                Ok(def) => current = def,
                Err(step) => return step,
            }
            previous = segment;
        }
        Step::Done(current)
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
        if info.package == self.items.package {
            match self.modules[&current].names.get(&segment.name).copied() {
                Some(binding) if visible(self.db, binding.vis, current, from) => Ok(binding.def),
                Some(_) => Err(Step::Failed(
                    segment.span,
                    ResolveErrorKind::Private { name: self.text(segment.name) },
                )),
                None if !last && Self::may_bind(pending, current, segment.name) => Err(Step::Deferred),
                None => Err(not_found(self)),
            }
        } else {
            let other = self.db.package_items(info.package);
            match other.modules[&current].items.get(&segment.name).copied() {
                Some(def) if self.db.def(def).vis == Visibility::Pub => Ok(def),
                Some(_) => Err(Step::Failed(
                    segment.span,
                    ResolveErrorKind::Private { name: self.text(segment.name) },
                )),
                None => Err(not_found(self)),
            }
        }
    }
}

/// Whether a name with visibility `vis` in module `owner` can be used from
/// module `from`. A private name is visible in its module and every module
/// nested in it.
pub(crate) fn visible(db: &Db, vis: Visibility, owner: DefId, from: DefId) -> bool {
    if vis == Visibility::Pub {
        return true;
    }
    if db.def(owner).package != db.def(from).package {
        return false;
    }
    let mut module = Some(from);
    while let Some(current) = module {
        if current == owner {
            return true;
        }
        module = db.def(current).parent;
    }
    false
}
