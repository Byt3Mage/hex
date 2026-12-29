//! Resolves the `use` items of one package. What a path means can depend on
//! other imports, since a name on it may itself be imported, so the imports
//! are tried in rounds: one whose path meets a name that another import may
//! still bind waits for the next round. When a round gets nowhere, those left
//! wait on each other, and are tried once more with no waiting.

use hex_syntax::{ast::Ident, fx::HashSet, symbol::Symbol};

use super::{Binding, DefId, DefKind, PathRoot, ResolveErrorKind, Vis, error};
use crate::{db::Db, diagnostics::Diagnostic, source::FileId};

/// One name that a `use` binds: `use a::{b, c as d};` is two.
pub(super) struct Import {
    pub file: FileId,
    /// The module the `use` is in.
    pub module: DefId,
    pub vis: Vis,
    /// At least one name.
    pub path: Vec<Ident>,
    pub alias: Option<Ident>,
}

impl Import {
    /// The name it binds.
    fn bound(&self) -> Ident {
        self.alias.unwrap_or(self.path[self.path.len() - 1])
    }
}

/// Why an import has no definition yet.
enum Stop {
    /// A name on the path may still be bound by another import.
    Waits,
    Fails(Ident, ResolveErrorKind),
}

/// Resolves `imports`, of the package whose root module is `root`, and binds
/// what they name. `deps` are the packages it can name, as root modules.
pub(super) fn resolve(
    db: &mut Db,
    root: DefId,
    deps: &[(Symbol, DefId)],
    imports: Vec<Import>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut resolver = Resolver {
        db,
        root,
        deps,
        waiting: HashSet::default(),
        diagnostics,
    };
    let mut left = imports;
    loop {
        resolver.waiting = left.iter().map(|import| (import.module, import.bound().name)).collect();
        let before = left.len();
        left.retain(|import| !resolver.import(import));
        if left.is_empty() {
            return;
        }
        if left.len() == before {
            break;
        }
    }
    resolver.waiting.clear();
    for import in &left {
        resolver.import(import);
    }
}

struct Resolver<'a> {
    db: &'a mut Db,
    root: DefId,
    deps: &'a [(Symbol, DefId)],
    /// The module and name of each import not yet resolved when the round
    /// began.
    waiting: HashSet<(DefId, Symbol)>,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl Resolver<'_> {
    fn text(&self, name: Ident) -> String {
        self.db.text(name.name).to_string()
    }

    /// Resolves `import`, and binds it or reports why it cannot be. Gives
    /// whether it is done with, rather than waiting.
    fn import(&mut self, import: &Import) -> bool {
        match self.target(import) {
            Ok(def) => self.bind(import, def),
            Err(Stop::Waits) => return false,
            Err(Stop::Fails(at, kind)) => self.diagnostics.push(error(import.file, at.span, kind)),
        }
        true
    }

    /// The definition the path of `import` names.
    fn target(&self, import: &Import) -> Result<DefId, Stop> {
        let fails = |at, kind| Err(Stop::Fails(at, kind));
        let mut last = import.path[0];
        let mut climbing = false;
        let mut def = match PathRoot::from_text(self.db.text(last.name)) {
            Some(PathRoot::Package) => self.root,
            Some(PathRoot::Super) => {
                climbing = true;
                match self.db.def(import.module).parent {
                    Some(parent) => parent,
                    None => return fails(last, ResolveErrorKind::SuperAtRoot),
                }
            }
            None => self.first(import.module, last)?,
        };
        for &segment in &import.path[1..] {
            match PathRoot::from_text(self.db.text(segment.name)) {
                Some(PathRoot::Super) if climbing => match self.db.def(def).parent {
                    Some(parent) => def = parent,
                    None => return fails(segment, ResolveErrorKind::SuperAtRoot),
                },
                Some(_) => return fails(segment, ResolveErrorKind::PathRootInside { name: self.text(segment) }),
                None => {
                    climbing = false;
                    def = self.member(import.module, def, last, segment)?;
                }
            }
            last = segment;
        }
        // The path may end at the module it starts from, which has no name
        // there to bind (spec 4.2.3).
        if import.alias.is_none() && PathRoot::from_text(self.db.text(last.name)).is_some() {
            return fails(last, ResolveErrorKind::UseNeedsAlias { name: self.text(last) });
        }
        Ok(def)
    }

    /// The first name of a path, looked up from `module` (spec 4.4.2).
    fn first(&self, module: DefId, name: Ident) -> Result<DefId, Stop> {
        if let Some(binding) = self.db.module_scope(module).names.get(&name.name) {
            return Ok(binding.def);
        }
        if self.waiting.contains(&(module, name.name)) {
            return Err(Stop::Waits);
        }
        if let Some(&(_, dep)) = self.deps.iter().find(|(dep, _)| *dep == name.name) {
            return Ok(dep);
        }
        // `core` makes its prelude as its own root is resolved.
        let in_core = self.db.def(self.root).package == Db::CORE;
        let prelude = if in_core { self.db.module_scope(self.root) } else { self.db.scope(Db::PRELUDE) };
        match prelude.names.get(&name.name) {
            Some(binding) if self.db.in_prelude(binding) => Ok(binding.def),
            None if in_core && self.waiting.contains(&(self.root, name.name)) => Err(Stop::Waits),
            _ => Err(Stop::Fails(
                name,
                ResolveErrorKind::UnresolvedName { name: self.text(name) },
            )),
        }
    }

    /// The name `segment` in `parent`, which the name `before` it on the
    /// path refers to, as seen from the module `from`.
    fn member(&self, from: DefId, parent: DefId, before: Ident, segment: Ident) -> Result<DefId, Stop> {
        if self.db.def(parent).kind != DefKind::Module {
            return Err(Stop::Fails(
                before,
                ResolveErrorKind::NotAModule { name: self.text(before) },
            ));
        }
        let name = self.text(segment);
        match self.db.module_scope(parent).names.get(&segment.name) {
            Some(binding) if self.db.visible(binding.vis, from) => Ok(binding.def),
            // An import of the same item may still widen the visibility.
            _ if self.waiting.contains(&(parent, segment.name)) => Err(Stop::Waits),
            Some(_) => Err(Stop::Fails(segment, ResolveErrorKind::Private { name })),
            None => {
                let module = self.text(before);
                Err(Stop::Fails(segment, ResolveErrorKind::NotInModule { name, module }))
            }
        }
    }

    /// Binds the name of `import` to `def`. When the module already has it
    /// under that name, the import only widens its visibility (spec 4.3.7).
    fn bind(&mut self, import: &Import, def: DefId) {
        let name = import.bound();
        if self.deps.iter().any(|&(dep, _)| dep == name.name) {
            let kind = ResolveErrorKind::DependencyName { name: self.text(name) };
            self.diagnostics.push(error(import.file, name.span, kind));
            return;
        }
        let scope = self.db.module_scopes[&import.module];
        let vis = match self.db.scope(scope).names.get(&name.name) {
            None => import.vis,
            Some(old) if old.def == def => self.wider(old.vis, import.vis),
            Some(_) => {
                let kind = ResolveErrorKind::Duplicate { name: self.text(name) };
                self.diagnostics.push(error(import.file, name.span, kind));
                return;
            }
        };
        let mark = self.db.mark_at(import.file, name.span.start);
        self.db.bind(scope, name.name, Binding { def, vis, mark });
    }

    /// The wider of two visibilities given in one module, so that the module
    /// one of them reaches to holds the other's.
    fn wider(&self, a: Vis, b: Vis) -> Vis {
        match (a, b) {
            (Vis::In(a), Vis::In(b)) => Vis::In(if self.db.is_within(a, b) { b } else { a }),
            _ => Vis::Pub,
        }
    }
}
