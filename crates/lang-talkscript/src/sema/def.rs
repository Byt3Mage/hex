use crate::syntax::{
    ast::{Ast, ItemId, ItemKind, Visibility},
    symbol::Symbol,
};

use super::intern::{Idx, define_idx};

define_idx!(FileId);
define_idx!(DefId);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefKind {
    Fn,
    Struct,
    Union,
    Enum,
    Trait,
    Impl,
    AssocType,
    Const,
    Use,
    Mod,
}

#[derive(Clone, Debug)]
pub struct DefData {
    pub kind: DefKind,
    /// `None` for impls; the alias for `use ... as name`.
    pub name: Option<Symbol>,
    pub vis: Visibility,
    pub file: FileId,
    pub item: ItemId,
    pub parent: Option<DefId>,
    /// Items nested in a trait, impl, or inline module, in source order.
    pub children: Vec<DefId>,
}

/// Every declaration in the program, across all files.
#[derive(Debug, Default)]
pub struct DefTable {
    defs: Vec<DefData>,
}

impl DefTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get(&self, def: DefId) -> &DefData {
        &self.defs[def.index()]
    }

    pub fn len(&self) -> usize {
        self.defs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (DefId, &DefData)> {
        self.defs
            .iter()
            .enumerate()
            .map(|(index, data)| (DefId::from_usize(index), data))
    }

    /// First definition among `defs` with the given name.
    pub fn find_in(&self, defs: &[DefId], name: Symbol) -> Option<DefId> {
        defs.iter().copied().find(|def| self.get(*def).name == Some(name))
    }

    /// Registers every item of `ast`, returning the file's top-level definitions.
    /// Items that failed to parse are skipped.
    pub fn collect_file(&mut self, file: FileId, ast: &Ast) -> Vec<DefId> {
        ast.root
            .iter()
            .filter_map(|item| self.collect_item(file, ast, *item, None))
            .collect()
    }

    fn collect_item(&mut self, file: FileId, ast: &Ast, item_id: ItemId, parent: Option<DefId>) -> Option<DefId> {
        let item = &ast[item_id];
        let (kind, nested): (DefKind, &[ItemId]) = match &item.kind {
            ItemKind::Fn(_) => (DefKind::Fn, &[]),
            ItemKind::Struct(_) => (DefKind::Struct, &[]),
            ItemKind::Union(_) => (DefKind::Union, &[]),
            ItemKind::Enum(_) => (DefKind::Enum, &[]),
            ItemKind::Trait(decl) => (DefKind::Trait, &decl.items),
            ItemKind::Impl(decl) => (DefKind::Impl, &decl.items),
            ItemKind::AssocType(_) => (DefKind::AssocType, &[]),
            ItemKind::Const(_) => (DefKind::Const, &[]),
            ItemKind::Use(_) => (DefKind::Use, &[]),
            ItemKind::Mod(decl) => (DefKind::Mod, decl.items.as_deref().unwrap_or(&[])),
            ItemKind::Error => return None,
        };
        let def = DefId::from_usize(self.defs.len());
        self.defs.push(DefData {
            kind,
            name: item.name().map(|ident| ident.name),
            vis: item.vis,
            file,
            item: item_id,
            parent,
            children: Vec::new(),
        });
        let children: Vec<DefId> = nested
            .iter()
            .filter_map(|child| self.collect_item(file, ast, *child, Some(def)))
            .collect();
        self.defs[def.index()].children = children;
        Some(def)
    }
}
