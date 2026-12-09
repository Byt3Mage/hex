//! Name resolution: collecting definitions, resolving `use` imports, and
//! resolving the names inside each definition.

mod body;
mod collect;
mod imports;
#[cfg(test)]
mod tests;

use crate::fx::HashMap;

use thiserror::Error;

pub(crate) use body::resolve_def;
pub use body::{DefResolution, Local};
pub use collect::{Import, ModuleData, PackageItems};
pub(crate) use collect::{package_items, package_items_cycle};
pub use imports::{Binding, DefMap, ModuleScope};
pub(crate) use imports::{def_map, visible};

use crate::{
    sema::tables::attributes::Attrs,
    source::FileId,
    syntax::{
        ast::{ItemId, Visibility},
        span::Span,
        symbol::Symbol,
    },
};

macro_rules! index_id {
    ($(#[$meta:meta])* $id:ident) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $id(u32);

        impl $id {
            pub const fn new(index: usize) -> Self {
                Self(index as u32)
            }

            pub fn index(self) -> usize {
                self.0 as usize
            }
        }

        $crate::idx!($id);
        $crate::dense_key!($id);
    };
}

index_id!(
    /// A package registered with `Db::add_file`.
    PackageId
);
index_id!(
    /// A module or item, unique across every package in the database.
    DefId
);
index_id!(
    /// A local binding, unique within one definition's resolution.
    LocalId
);
index_id!(
    /// The items declared directly in one block.
    BlockScopeId
);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefKind {
    Module,
    Fn,
    Struct,
    Union,
    Enum,
    Trait,
    Impl,
    Const,
}

/// Where an item's name is declared: directly in a module, or in a block.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ItemScope {
    Module(DefId),
    Block(BlockScopeId),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockScope {
    pub parent: ItemScope,
    pub items: HashMap<Symbol, DefId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefData {
    pub kind: DefKind,
    /// `None` only for impls. A package's root module is named after the package.
    pub name: Option<Symbol>,
    pub name_span: Span,
    /// The file holding the definition's AST; for a module, the file holding
    /// its items.
    pub file: FileId,
    /// The file holding the declaration: the file a definition or inline
    /// module is written in. A file module counts as declared by its own
    /// file, and a directory module by its parent's.
    pub decl_file: FileId,
    /// The declaring item in `decl_file`; `None` for a package root and for
    /// file and directory modules, which the directory tree declares.
    pub item: Option<ItemId>,
    /// The enclosing module, impl, trait or function; `None` for a package root.
    pub parent: Option<DefId>,
    /// The nearest enclosing module, or the definition itself for a module.
    pub module: DefId,
    pub package: PackageId,
    pub vis: Visibility,
    pub scope: ItemScope,
    /// What its `#[...]` attributes say, checked when it was collected;
    /// none for a module without a declaration.
    pub attrs: Attrs,
}

// # How to add a built-in name
//
// Add a row `Variant => "name",` to the `builtins!` table below. The name
// then resolves everywhere, after the `core` prelude, as `Res::Builtin`.
// Semantic analysis decides what the name means.
macro_rules! builtins {
    ($($variant:ident => $name:literal,)*) => {
        /// A name built into the compiler. The rest of the prelude is the `pub`
        /// names bound at the root of `core`.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Builtin {
            $($variant,)*
        }

        impl Builtin {
            pub const ALL: &'static [Builtin] = &[$(Builtin::$variant,)*];

            pub fn name(self) -> &'static str {
                match self {
                    $(Builtin::$variant => $name,)*
                }
            }

            pub fn from_name(name: &str) -> Option<Builtin> {
                match name {
                    $($name => Some(Builtin::$variant),)*
                    _ => None,
                }
            }
        }
    };
}

builtins! {
    Bool => "bool",
    Char => "char",
    Void => "void",
    Never => "never",
    I8 => "i8",
    I16 => "i16",
    I32 => "i32",
    I64 => "i64",
    U8 => "u8",
    U16 => "u16",
    U32 => "u32",
    U64 => "u64",
    F32 => "f32",
    F64 => "f64",
    Int => "int",
    Uint => "uint",
    Float => "float",
    Str => "str",
    Any => "any",
}

/// What a name in an expression, type or pattern refers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Res {
    Def(DefId),
    Local(LocalId),
    /// The `index`th parameter in `<...>` of a function or impl, or in `(...)`
    /// of a struct, union or trait.
    Generic {
        owner: DefId,
        index: u32,
    },
    /// `Self` inside the struct, union, enum, trait or impl `owner`.
    SelfType(DefId),
    Builtin(Builtin),
}

/// What a bare name in a pattern does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PatRes {
    Binding(LocalId),
    /// Compares against a `const` item.
    Const(DefId),
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ResolveErrorKind {
    #[error("cannot find `{name}` in this scope")]
    UnresolvedName { name: String },
    #[error("cannot find `{name}` in module `{module}`")]
    NotInModule { name: String, module: String },
    #[error("`{name}` is private")]
    Private { name: String },
    #[error("`{name}` is not a module")]
    NotAModule { name: String },
    #[error("unresolved import `{name}`")]
    UnresolvedImport { name: String },
    #[error("`{name}` is defined more than once in this scope")]
    Duplicate { name: String },
    #[error(
        "`{name}` cannot name a module: a module file or directory is named with an identifier that is not a keyword"
    )]
    BadModuleName { name: String },
    #[error("`{name}` only starts a path")]
    PathRootInside { name: &'static str },
    #[error("`{name}` must be followed by `::` and a name")]
    PathRootAlone { name: &'static str },
    #[error("the root module has no parent for `super` to name")]
    SuperAtRoot,
    #[error("`pub(super)` in the root module: it has no parent")]
    PubSuperAtRoot,
    #[error("`{name}` is the name of a dependency, so nothing else in this package may have it")]
    DependencyName { name: String },
    #[error("root file of package `{package}` not found at `{path}`")]
    PackageRootNotFound { package: String, path: String },
    #[error("the module file `{path}` cannot be read as UTF-8 text")]
    UnreadableModule { path: String },
    #[error("`{what}` is only allowed at module level")]
    ModuleLevelOnly { what: &'static str },
    #[error("use of undeclared label `{name}`")]
    UndefinedLabel { name: String },
    #[error("`break` outside of a loop")]
    BreakOutsideLoop,
    #[error("`continue` outside of a loop")]
    ContinueOutsideLoop,
    #[error("`{name}` is bound more than once in the same pattern or parameter list")]
    DuplicateBinding { name: String },
    #[error("`{name}` is not bound in every alternative of this pattern")]
    OrPatternMismatch { name: String },
    #[error("`Self` is only available inside a type, trait or impl")]
    SelfOutsideImpl,
    #[error("a comptime parameter must be a plain name")]
    ComptimeParamPattern,
}
