//! The attributes an item may carry in `#[...]`, which items accept each
//! one, and what argument it takes. Anything not listed is an error, so a
//! misspelled attribute never passes silently.
//!
//! # How to add an attribute
//!
//! 1. Add a row to `ATTRIBUTES`.
//! 2. Add a field to `Attrs` and set it in `check`, so the items that use
//!    the attribute can read it.

use super::{
    builtins::{Special, special},
    intrinsics::{Intrinsic, intrinsic},
};
use crate::{
    resolve::DefKind,
    sema::{errors::SemaErrorKind, lower_ty::Lower},
    syntax::ast::{AttrArg, Item},
};

/// The argument an attribute takes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AttrArgs {
    /// `#[builtin]`.
    None,
    /// `#[intrinsic(vec_push)]`: exactly one name.
    OneName,
}

pub struct AttrRule {
    pub name: &'static str,
    pub on: &'static [DefKind],
    pub args: AttrArgs,
}

pub const ATTRIBUTES: &[AttrRule] = &[
    // A function a library or the runtime supplies, which the VM calls
    // directly, linked by its path from the module `native` (spec 12.3).
    AttrRule {
        name: "native",
        on: &[DefKind::Fn],
        args: AttrArgs::None,
    },
    // A function a library or the runtime supplies, which runs through the
    // VM's `SYSCALL` and the runtime's dispatch, linked by its path (spec
    // 12.3).
    AttrRule {
        name: "syscall",
        on: &[DefKind::Fn],
        args: AttrArgs::None,
    },
    // An opaque struct standing for a resource its library holds outside
    // the VM, which only the library makes and releases (spec 12.3); allowed
    // only in a library's package.
    AttrRule {
        name: "resource",
        on: &[DefKind::Struct],
        args: AttrArgs::None,
    },
    // A function or type whose behaviour the compiler supplies; allowed only
    // in `core`.
    AttrRule {
        name: "intrinsic",
        on: &[DefKind::Fn, DefKind::Struct],
        args: AttrArgs::OneName,
    },
    // A function bound at the root of `core` that `@name(...)` calls, named
    // by its own name; allowed only in `core`.
    AttrRule {
        name: "builtin",
        on: &[DefKind::Fn],
        args: AttrArgs::None,
    },
    // A builtin the checker types itself, named by its row in
    // `tables::builtins`; allowed only in `core`.
    AttrRule {
        name: "special",
        on: &[DefKind::Fn],
        args: AttrArgs::OneName,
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
    /// `#[resource]`: an opaque struct standing for a library's resource.
    pub resource: bool,
    /// True when `#[native]`, `#[syscall]`, `#[intrinsic]` or `#[special]` is present, even malformed:
    /// the body comes from elsewhere, so a mistake in the attribute is not
    /// also reported as a missing body.
    pub body_supplied: bool,
}

/// Checks `item`'s attributes against the table and returns what they say.
/// `kind` is the item's definition kind and `what` describes it in messages.
pub fn check(lower: &mut Lower, item: &Item, kind: DefKind, what: &'static str) -> Attrs {
    let mut attrs = Attrs::default();
    let parsed = lower.ast();
    for attr in parsed.ast.list(item.attrs) {
        let name = lower.db.name(attr.name.name).to_string();
        let Some(rule) = ATTRIBUTES
            .iter()
            .find(|rule| rule.name == name && rule.on.contains(&kind))
        else {
            lower.error(attr.span, SemaErrorKind::UnknownAttribute { name, what });
            continue;
        };
        if matches!(rule.name, "native" | "syscall" | "intrinsic" | "special") {
            attrs.body_supplied = true;
        }
        let arg_name = match (rule.args, parsed.ast.list(attr.args)) {
            (AttrArgs::None, []) => None,
            (AttrArgs::OneName, [AttrArg::Name(arg)]) => Some(lower.db.name(arg.name).to_string()),
            (AttrArgs::None, _) => {
                lower.error(
                    attr.span,
                    SemaErrorKind::AttributeArgs { name, expected: "no arguments" },
                );
                continue;
            }
            (AttrArgs::OneName, _) => {
                lower.error(attr.span, SemaErrorKind::AttributeArgs { name, expected: "one name" });
                continue;
            }
        };
        match rule.name {
            "native" => attrs.foreign = Some(ForeignKind::Native),
            "resource" => {
                if lower.db.is_library(lower.db.def(lower.owner).package) {
                    attrs.resource = true;
                } else {
                    lower.error(attr.span, SemaErrorKind::ResourceOutsideLibrary);
                }
            }
            "syscall" => attrs.foreign = Some(ForeignKind::Syscall),
            "builtin" => {
                if lower.db.def(lower.owner).package != lower.db.core_package() {
                    lower.error(attr.span, SemaErrorKind::BuiltinOutsideCore);
                } else {
                    attrs.builtin = true;
                }
            }
            "intrinsic" => {
                let arg = arg_name.expect("`intrinsic` takes one name");
                let package = lower.db.def(lower.owner).package;
                if package != lower.db.core_package() {
                    lower.error(attr.span, SemaErrorKind::IntrinsicOutsideCore);
                } else if let Some(found) = intrinsic(&arg) {
                    attrs.intrinsic = Some(found);
                } else {
                    lower.error(attr.span, SemaErrorKind::UnknownIntrinsic { name: arg });
                }
            }
            "special" => {
                let arg = arg_name.expect("`special` takes one name");
                let package = lower.db.def(lower.owner).package;
                if package != lower.db.core_package() {
                    lower.error(attr.span, SemaErrorKind::BuiltinOutsideCore);
                } else if let Some(found) = special(&arg) {
                    attrs.special = Some(found);
                } else {
                    lower.error(attr.span, SemaErrorKind::UnknownSpecial { name: arg });
                }
            }
            _ => unreachable!("every row of ATTRIBUTES is handled here"),
        }
    }
    attrs
}
