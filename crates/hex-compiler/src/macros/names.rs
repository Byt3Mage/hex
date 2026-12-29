//! What a name means that is in the code of a macro (spec 7.10.8). It is what it means where
//! the `quote` is written, and never where that is put.

use std::iter::successors;

use hex_syntax::{ast::Ident, symbol::Symbol};

use super::{Db, Mark};
use crate::{
    resolve::{DefId, PackageId, ScopeId, Vis},
    source::FileId,
};

/// A name with whose it is. Two are one variable only when both are the same.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Marked {
    pub name: Symbol,
    pub mark: Mark,
}

impl Db {
    pub(crate) fn marked(&self, file: FileId, name: Ident) -> Marked {
        Marked {
            name: name.name,
            mark: self.mark_at(file, name.span.start),
        }
    }

    /// Whether a name with the mark `mark` is a variable that is declared with the mark
    /// `declared`.
    pub(crate) fn sees(&self, mark: Mark, declared: Mark) -> bool {
        self.macros.sees(mark, declared)
    }

    /// `sees`, for an item. One that a macro makes is there for the program as any other is.
    pub(crate) fn sees_item(&self, mark: Mark, declared: Mark) -> bool {
        (mark == Mark::NONE) || self.macros.sees(mark, declared)
    }

    /// Whether `package` is one as it is written, to run its macros in.
    pub(crate) fn is_version(&self, package: PackageId) -> bool {
        self.macros.version == Some(package)
    }

    /// What `name` means in the scope `scope` of the module `module`, but for the names that
    /// the compiler has.
    pub(crate) fn outside(&self, name: Marked, scope: ScopeId, module: DefId) -> Option<DefId> {
        if name.mark == Mark::NONE {
            return self.outside_of(name.name, scope, module);
        }
        let home = self.home(name.mark, self.def(module).package)?;
        // What the quote declares itself comes first.
        let mut around = successors(Some(scope), |&scope| self.scope(scope).parent);
        let own = around.find_map(|scope| {
            let binding = self.scope(scope).names.get(&name.name)?;
            self.sees(name.mark, binding.mark).then_some(binding.def)
        });
        own.or_else(|| self.outside_of(name.name, self.module_scopes[&home], home))
    }

    fn outside_of(&self, name: Symbol, scope: ScopeId, module: DefId) -> Option<DefId> {
        let named = |scope: ScopeId| self.scope(scope).names.get(&name).map(|binding| binding.def);
        let package = self.def(module).package;
        let own = successors(Some(scope), |&scope| self.scope(scope).parent).find_map(named);
        if own.is_none() && (self.macros.version == Some(package)) {
            self.macros.missed.borrow_mut().insert((module, name));
        }
        own.or_else(|| {
            let deps = &self.items_done(package)?.deps;
            deps.iter().find(|(dep, _)| *dep == name).map(|&(_, root)| root)
        })
        .or_else(|| named(Db::PRELUDE))
    }

    /// The module that a name with the mark `mark` is written in, for code of `package`.
    fn home(&self, mark: Mark, package: PackageId) -> Option<DefId> {
        let home = self.macros.quoted(mark)?.home;
        Some(self.same_module(home, package))
    }

    /// The module of `package` that stands for `module`, when that is one of the same package
    /// as it was before its macros ran.
    pub(super) fn same_module(&self, module: DefId, package: PackageId) -> DefId {
        let own = self.def(module);
        if (own.package == package) || (self.written_package(own.package) != self.written_package(package)) {
            return module;
        }
        if let Some(&known) = self.macros.same.borrow().get(&(module, package)) {
            return known;
        }
        let found = match (own.parent, own.name) {
            (Some(parent), Some(name)) => {
                let parent = self.same_module(parent, package);
                let own = self.module_scope(parent).names.get(&name.name);
                own.map_or(parent, |binding| binding.def)
            }
            _ => self.items_root(package).unwrap_or(module),
        };
        self.macros.same.borrow_mut().insert((module, package), found);
        found
    }

    /// Whether what has the visibility `vis` can be named at `at` in code of the module
    /// `module`. The code of a macro can name what its own module can too.
    pub(crate) fn visible_at(&self, vis: Vis, file: FileId, at: u32, module: DefId) -> bool {
        self.visible(vis, module) || self.visible(vis, self.viewer(file, at, module))
    }

    /// The module that the code at `at` is written in, which is put in the module `module`.
    pub(crate) fn viewer(&self, file: FileId, at: u32, module: DefId) -> DefId {
        self.home(self.mark_at(file, at), self.def(module).package)
            .unwrap_or(module)
    }

    /// The scope whose traits have methods for what is at `at`, in code of the scope `scope`.
    pub(crate) fn traits_from(&self, file: FileId, at: u32, scope: ScopeId, module: DefId) -> ScopeId {
        match self.home(self.mark_at(file, at), self.def(module).package) {
            Some(home) => self.module_scopes[&home],
            None => scope,
        }
    }

    /// Whether `def` is one that a macro of the package that is being expanded gave, or is
    /// said with the help of one. The code of a macro of the package uses none.
    pub(crate) fn is_generated(&self, def: DefId) -> bool {
        let own = self.def(def);
        if self.macros.version != Some(own.package) {
            return false;
        }
        let (Some(item), Some(made), Some(parsed)) = (own.item, self.macros.made(own.file), self.ast_done(own.file))
        else {
            return false;
        };
        let item = &parsed.ast[item];
        // What is in the body of a function is not a part of what it is.
        let end = match &item.kind {
            hex_syntax::ast::ItemKind::Fn(decl) => decl.body.map_or(item.span.end, |body| body.span.start),
            hex_syntax::ast::ItemKind::Mod(_) => item.decl,
            _ => item.span.end,
        };
        let mut results = made.results.iter();
        results.any(|own| {
            let is_in = (own.start <= item.span.start) && (item.span.end <= own.end);
            is_in || ((item.span.start <= own.start) && (own.start < end))
        })
    }

    /// `name` with a number after it, as nothing in the program is named.
    pub(crate) fn unused(&mut self, name: Symbol) -> String {
        let base = self.text(name).to_string();
        for number in 1.. {
            let new = format!("{base}_{number}");
            if self.interner.get(&new).is_none() {
                self.interner.intern(&new);
                return new;
            }
        }
        base
    }
}
