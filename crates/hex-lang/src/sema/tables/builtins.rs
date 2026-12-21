//! The builtins the checker types itself, because they act like syntax
//! rather than functions: `@field` reads the field a comptime `Field`
//! names as a place, `@typeof` gives the type of an expression it never
//! evaluates, `@tag` and `@tagname` read the active variant of a union
//! (`@tagname` also names a plain enum's variant) through any number of
//! references, `@offsetof` gives the offset of the field a comptime
//! `Field` names, `@construct` builds a struct or union from comptime
//! `Field`s and a tuple of values, as a literal would, and `@error` is a
//! compile error wherever the checker meets it.
//!
//! Each is declared in `core/builtins.hxl` with
//! `#[builtin] #[special(name)]`, so every builtin is listed in one place. The checker handles each row in
//! `sema::check::special`, and MIR lowering in `mir::lower::special`; the
//! arguments are never checked against the declaration. The declaration
//! still writes what a signature can say, for readers and tools: each
//! takes `val: T`, since the argument may be a value or any number of
//! references to one, and the result type is written where there is one,
//! which the checker gives the result. `@field` has none to write: its
//! field gives it.

//! # How to add a special builtin
//!
//! 1. Declare it in `core/builtins.hxl`, and bind it in `core.hxl`, as
//!    `#[builtin] #[special(my_name)] pub fn
//!    my_name<T>(val: T): R;` with a doc comment saying what it does,
//!    writing the parameters and the result type as far as a signature can
//!    say them.
//! 2. Add a variant to `Special` and a row `("my_name", Special::MyName)`
//!    to `SPECIALS`.
//! 3. Check it in `sema::check::special` and lower it in
//!    `mir::lower::special`.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Special {
    /// `@field(x, f)`: the field of `x` that the comptime `Field` `f`
    /// names, exactly as `x.name` would read it.
    Field,
    /// `@typeof(e)`: the type of `e`, which is never evaluated.
    TypeOf,
    /// `@tag(x)`: the index of a union's active variant, as an `int`.
    Tag,
    /// `@tagname(x)`: the name of a union's active variant or of a plain
    /// enum's variant, as a `&str`.
    TagName,
    /// `@offsetof(T, f)`: the byte offset in `T` of the field the comptime
    /// `Field` `f` names, as an `int`.
    OffsetOf,
    /// `@construct(T, fields, values)`: a `T` whose listed fields take the
    /// tuple's values.
    Construct,
    /// `@error(msg)`: a compile error with the comptime `&str` `msg`.
    Error,
    /// `@decls(x)`: the declarations of the comptime module, named type
    /// or single-trait constraint `x`, as a `&[Decl]`.
    Decls,
    /// `@decl(x, d)`: exactly what the path `x::name` would be, for the
    /// comptime `Decl` `d` listed from `x`.
    Decl,
}

pub const SPECIALS: &[(&str, Special)] = &[
    ("field", Special::Field),
    ("typeof", Special::TypeOf),
    ("tag", Special::Tag),
    ("tagname", Special::TagName),
    ("offsetof", Special::OffsetOf),
    ("construct", Special::Construct),
    ("error", Special::Error),
    ("decls", Special::Decls),
    ("decl", Special::Decl),
];

/// The special builtin named `name` in a `#[special(name)]` attribute.
pub fn special(name: &str) -> Option<Special> {
    SPECIALS.iter().find(|(n, _)| *n == name).map(|(_, s)| *s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sema::test_support::{app, core};

    /// Every row is bound in `core` as a builtin of the same name
    /// marked with that row, and no row is listed twice.
    #[test]
    fn every_row_is_declared_in_core() {
        let (mut db, _) = app("");
        for (i, (name, which)) in SPECIALS.iter().enumerate() {
            for (other_name, other) in &SPECIALS[(i + 1)..] {
                assert_ne!(name, other_name);
                assert_ne!(which, other);
            }
            let def = core(&mut db, name);
            let attrs = db.fn_sig(def).attrs;
            assert!(attrs.builtin, "`{name}` is a builtin");
            assert_eq!(attrs.special, Some(*which), "`{name}` is marked `#[special({name})]`");
        }
    }
}
