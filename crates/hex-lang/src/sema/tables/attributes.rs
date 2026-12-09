//! The attributes an item may carry in `#[...]`, which items accept each
//! one, and what argument it takes. Anything not listed is an error, so a
//! misspelled attribute never passes silently.
//!
//! Every item's attributes are checked once, when the package's items are
//! collected (`resolve::collect`), `use` and `mod` included, and kept with
//! its definition (`DefData::attrs`).
//!
//! # How to add an attribute
//!
//! 1. Add a variant to `AttrKind` and a row to `ATTRIBUTES`.
//! 2. Add a field to `Attrs` and set it in `check`, so the items that use
//!    the attribute can read it.

use super::{
    builtins::{Special, special},
    intrinsics::{Intrinsic, intrinsic},
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefKind, PackageId},
    sema::errors::SemaErrorKind,
    source::FileId,
    syntax::ast::{Ast, AttrArg, Item},
};

/// The attributes the compiler knows.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AttrKind {
    /// A function a library or the runtime supplies, which the VM calls
    /// directly, linked by its path from the module of natives (spec 12.3).
    Native,
    /// A function a library or the runtime supplies, which runs through the
    /// VM's `SYSCALL` and the runtime's dispatch, linked by its path (spec
    /// 12.3).
    Syscall,
    /// An opaque struct standing for a resource its library holds outside
    /// the VM, which only the library makes and releases (spec 12.3);
    /// allowed only in a library's package.
    Resource,
    /// `#[intrinsic(name)]`: a function or type whose behaviour the
    /// compiler supplies; allowed only in `core`.
    Intrinsic,
    /// A function bound at the root of `core` that `@name(...)` calls,
    /// named by its own name; allowed only in `core`.
    Builtin,
    /// `#[special(name)]`: a builtin the checker types itself, named by its
    /// row in `tables::builtins`; allowed only in `core`.
    Special,
}

impl AttrKind {
    /// Whether the attribute takes one name, as `#[intrinsic(vec_push)]`
    /// does, rather than nothing.
    fn takes_name(self) -> bool {
        matches!(self, AttrKind::Intrinsic | AttrKind::Special)
    }
}

pub struct AttrRule {
    pub name: &'static str,
    pub kind: AttrKind,
    /// The kinds of definition that accept it. A `use` accepts none.
    pub on: &'static [DefKind],
}

pub const ATTRIBUTES: &[AttrRule] = &[
    AttrRule {
        name: "native",
        kind: AttrKind::Native,
        on: &[DefKind::Fn],
    },
    AttrRule {
        name: "syscall",
        kind: AttrKind::Syscall,
        on: &[DefKind::Fn],
    },
    AttrRule {
        name: "resource",
        kind: AttrKind::Resource,
        on: &[DefKind::Struct],
    },
    AttrRule {
        name: "intrinsic",
        kind: AttrKind::Intrinsic,
        on: &[DefKind::Fn, DefKind::Struct],
    },
    AttrRule {
        name: "builtin",
        kind: AttrKind::Builtin,
        on: &[DefKind::Fn],
    },
    AttrRule {
        name: "special",
        kind: AttrKind::Special,
        on: &[DefKind::Fn],
    },
];

/// How code outside the VM runs a function declared `#[native]` or
/// `#[syscall]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ForeignKind {
    Native,
    Syscall,
}

/// What an item's attributes say about it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Attrs {
    /// `#[native]` or `#[syscall]`.
    pub foreign: Option<ForeignKind>,
    /// `#[builtin]`: callable as `@name(...)`.
    pub builtin: bool,
    pub intrinsic: Option<Intrinsic>,
    /// `#[special(name)]`: a builtin the checker types itself.
    pub special: Option<Special>,
    /// `#[resource]` in a library's package: an opaque struct standing for
    /// a library's resource.
    pub resource: bool,
    /// True when `#[native]`, `#[syscall]`, `#[intrinsic]` or `#[special]` is present, even malformed:
    /// the body comes from elsewhere, so a mistake in the attribute is not
    /// also reported as a missing body.
    pub body_supplied: bool,
}

/// Checks the attributes of `item`, in `file` of `package`, against the
/// table, and gives what they say. `kind` is the item's kind of
/// definition, or `None` for a `use`, which accepts no attribute.
pub fn check(
    db: &Db,
    package: PackageId,
    file: FileId,
    ast: &Ast,
    item: &Item,
    kind: Option<DefKind>,
) -> (Attrs, Vec<Diagnostic>) {
    let mut attrs = Attrs::default();
    let mut errors = Vec::new();
    let mut error = |span, kind| errors.push(Diagnostic::sema(file, span, kind));
    let in_core = package == db.core_package();
    for attr in ast.list(item.attrs) {
        let name = db.name(attr.name.name).to_string();
        let Some(rule) = ATTRIBUTES
            .iter()
            .find(|rule| (rule.name == name) && kind.is_some_and(|kind| rule.on.contains(&kind)))
        else {
            error(
                attr.span,
                SemaErrorKind::UnknownAttribute { name, what: describe(kind) },
            );
            continue;
        };
        if matches!(
            rule.kind,
            AttrKind::Native | AttrKind::Syscall | AttrKind::Intrinsic | AttrKind::Special
        ) {
            attrs.body_supplied = true;
        }
        // The name an attribute that takes one is given; empty otherwise.
        let arg = match (rule.kind.takes_name(), ast.list(attr.args)) {
            (true, [AttrArg::Name(arg)]) => db.name(arg.name).to_string(),
            (false, []) => String::new(),
            (takes_name, _) => {
                let expected = if takes_name { "one name" } else { "no arguments" };
                error(attr.span, SemaErrorKind::AttributeArgs { name, expected });
                continue;
            }
        };
        match rule.kind {
            AttrKind::Native => attrs.foreign = Some(ForeignKind::Native),
            AttrKind::Syscall => attrs.foreign = Some(ForeignKind::Syscall),
            AttrKind::Resource if db.is_library(package) => attrs.resource = true,
            AttrKind::Resource => error(attr.span, SemaErrorKind::ResourceOutsideLibrary),
            AttrKind::Builtin if in_core => attrs.builtin = true,
            AttrKind::Builtin => error(attr.span, SemaErrorKind::BuiltinOutsideCore),
            AttrKind::Special if !in_core => error(attr.span, SemaErrorKind::BuiltinOutsideCore),
            AttrKind::Intrinsic if !in_core => error(attr.span, SemaErrorKind::IntrinsicOutsideCore),
            AttrKind::Intrinsic => match intrinsic(&arg) {
                Some(found) => attrs.intrinsic = Some(found),
                None => error(attr.span, SemaErrorKind::UnknownIntrinsic { name: arg }),
            },
            AttrKind::Special => match special(&arg) {
                Some(found) => attrs.special = Some(found),
                None => error(attr.span, SemaErrorKind::UnknownSpecial { name: arg }),
            },
        }
    }
    (attrs, errors)
}

/// How a message names an item of `kind`.
fn describe(kind: Option<DefKind>) -> &'static str {
    match kind {
        Some(DefKind::Fn) => "a function",
        Some(DefKind::Struct) => "a struct",
        Some(DefKind::Union) => "a union",
        Some(DefKind::Enum) => "an enum",
        Some(DefKind::Trait) => "a trait",
        Some(DefKind::Impl) => "an impl",
        Some(DefKind::Const) => "a constant",
        Some(DefKind::Module) => "a module",
        None => "a `use`",
    }
}
