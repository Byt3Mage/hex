//! The attributes, which are a closed set (spec 4.6): what each goes on, what
//! it takes, and whether it is a promise. What an argument means is for the
//! stage that uses the attribute.
//!
//! # How to add an attribute
//!
//! Add a row to `ATTRS`.

use hex_syntax::ast::{Ast, Attr, AttrArg, Lit};

use super::{DefKind, ResolveErrorKind};
use crate::db::Db;

/// What an attribute is written with.
enum Args {
    None,
    /// None, or `("text")`
    MaybeText,
    /// `("text")`
    Text,
    /// `(name)`
    Name,
    /// `(word)`, with one of these words.
    OneOf(&'static [&'static str]),
    /// Names, at least one.
    Names,
    /// Checked where it is read.
    Any,
}

struct Rule {
    name: &'static str,
    kinds: &'static [DefKind],
    /// The `kinds`, for a message.
    on: &'static str,
    args: Args,
    /// How it is written, for a message.
    form: &'static str,
    is_unsafe: bool,
    in_core: bool,
}

const FNS: &[DefKind] = &[DefKind::Fn];
const STATICS: &[DefKind] = &[DefKind::Static];
const TYPES: &[DefKind] = &[DefKind::Struct, DefKind::Union];
const PLACED: &[DefKind] = &[DefKind::Fn, DefKind::Static];

const PLAIN: Rule = Rule {
    name: "",
    kinds: FNS,
    on: "a function",
    args: Args::None,
    form: "alone",
    is_unsafe: false,
    in_core: false,
};

#[rustfmt::skip]
const ATTRS: &[Rule] = &[
    Rule { name: "intrinsic", kinds: &[DefKind::Fn, DefKind::Struct], on: "a function or a struct", args: Args::Name, form: "with the name of an operation, as in `intrinsic(add)`", in_core: true, ..PLAIN },
    Rule { name: "builtin", in_core: true, args: Args::MaybeText, form: "alone, or as `builtin(\"name\")`", ..PLAIN },
    Rule { name: "special", args: Args::Name, form: "with the name of a builtin, as in `special(typeof)`", in_core: true, ..PLAIN },
    Rule { name: "global_allocator", kinds: STATICS, on: "a static", ..PLAIN },
    Rule { name: "repr", kinds: TYPES, on: "a struct or a union", args: Args::Any, ..PLAIN },
    Rule { name: "thread_local", kinds: STATICS, on: "a static", ..PLAIN },
    Rule { name: "trap_handler", ..PLAIN },
    Rule { name: "start", is_unsafe: true, ..PLAIN },
    Rule { name: "inline", args: Args::OneOf(&["always", "never"]), form: "as `inline(always)` or `inline(never)`", ..PLAIN },
    Rule { name: "cold", ..PLAIN },
    Rule { name: "link_section", kinds: PLACED, on: "a function or a static", args: Args::Text, form: "with the name of a section, as in `link_section(\".text\")`", is_unsafe: true, ..PLAIN },
    Rule { name: "export_name", kinds: PLACED, on: "a function or a static", args: Args::Text, form: "with the name of a symbol, as in `export_name(\"start\")`", is_unsafe: true, ..PLAIN },
    Rule { name: "target_feature", args: Args::Names, form: "with processor features, as in `target_feature(avx2)`", ..PLAIN },
    Rule { name: "naked", ..PLAIN },
    Rule { name: "must_use", kinds: TYPES, on: "a struct or a union", ..PLAIN },
    Rule { name: "link", kinds: &[DefKind::Foreign], on: "an `extern` block", args: Args::Text, form: "with the name of a library, as in `link(\"z\")`", ..PLAIN },
];

/// What is wrong with `attr` on a declaration of the kind `kind`.
pub(super) fn check(db: &Db, ast: &Ast, attr: &Attr, kind: DefKind, in_core: bool) -> Option<ResolveErrorKind> {
    let name = db.text(attr.name.name);
    let owned = || name.to_string();
    let Some(rule) = ATTRS.iter().find(|rule| rule.name == name) else {
        return Some(ResolveErrorKind::UnknownAttr { name: owned() });
    };
    let args = ast.list(attr.args);
    let word = |arg: &AttrArg| match *arg {
        AttrArg::Name { name, arg: None } => Some(db.text(name.name)),
        _ => None,
    };
    let fits = match (&rule.args, args) {
        (Args::None | Args::MaybeText, []) | (Args::Any, _) => true,
        (Args::Text | Args::MaybeText, [AttrArg::Lit { lit: Lit::Str(_), .. }]) => true,
        (Args::Name, [arg]) => word(arg).is_some(),
        (Args::OneOf(words), [arg]) => word(arg).is_some_and(|word| words.contains(&word)),
        (Args::Names, args) => !args.is_empty() && args.iter().all(|arg| word(arg).is_some()),
        _ => false,
    };
    Some(if !rule.kinds.contains(&kind) {
        ResolveErrorKind::AttrHere { name: owned(), on: rule.on }
    } else if rule.in_core && !in_core {
        ResolveErrorKind::AttrInCore { name: owned() }
    } else if !fits {
        ResolveErrorKind::AttrArgs { name: owned(), form: rule.form }
    } else if rule.is_unsafe && !attr.is_unsafe {
        let form = if matches!(rule.args, Args::None) { owned() } else { format!("{}(...)", rule.name) };
        ResolveErrorKind::AttrNeedsUnsafe { name: owned(), form }
    } else if attr.is_unsafe && !rule.is_unsafe {
        ResolveErrorKind::AttrNoUnsafe { name: owned() }
    } else {
        return None;
    })
}
