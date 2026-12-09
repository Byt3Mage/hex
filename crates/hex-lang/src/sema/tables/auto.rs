//! The core traits the compiler implements itself, for types whose
//! implementation no single impl could write: the primitives, built-in
//! compound types such as `?T` and `[T; N]`, and anonymous structs, whose
//! impls would need one for each number of fields.
//!
//! Traits are named by their name at the root of `core`. Every row
//! here is a fact `core` does not state, so an impl written for the
//! same trait and type is rejected as a conflict.
//!
//! Two traits are not in these tables because they are rules rather than
//! lists: `Copy` and `Move` (see `traits::copy`), and `Call` for function
//! types (see `traits::solve`).
//!
//! A primitive's operator traits take the primitive itself on the right
//! and give it back as `Output`: `i32` is `Add(i32)` with `Output = i32`.
//! Shifts are the exception: the amount may be any integer type, so `i64`
//! is `Shl(R)` for every integer type `R`. Written impls cannot do this,
//! since coherence keeps one impl per argument constructor, but the
//! compiler's own rows are not impls.
//!
//! What the operations mean is up to MIR lowering: integer `==` and `<`
//! compare values, float `==` and `<` are IEEE comparisons, and float
//! `Ord::cmp` uses the IEEE total order, so sorting always gets an answer.
//!
//! # How to add a row
//!
//! To make primitives implement a core trait, add a row to `PRIMS` naming
//! the trait, what its argument is (`Rhs`), and the primitives, using the
//! groups below or a list of your own. To make a built-in compound type
//! implement one, add the `Shape` to the trait's row in `SHAPES`; a new
//! kind of shape also needs a case in `shape_of`. The trait must exist in
//! `core`, and lowering must know how to emit its operations for the
//! new types, or a row in `BODIES` must name the `core` function that
//! implements it.

use crate::{
    db::Db,
    resolve::DefKind,
    sema::ty::{
        Prim::{self, *},
        TyId, TyKind,
    },
};
use crate::{lang::LangItems, resolve::DefId};

const INTS: &[Prim] = &[I8, I16, I32, I64, U8, U16, U32, U64];
const NUMBERS: &[Prim] = &[I8, I16, I32, I64, U8, U16, U32, U64, F32, F64];
const SIGNED_AND_FLOATS: &[Prim] = &[I8, I16, I32, I64, F32, F64];
/// Primitives that compare: `false < true`, characters by code point.
const COMPARABLE: &[Prim] = &[Bool, Char, I8, I16, I32, I64, U8, U16, U32, U64, F32, F64];
const BOOL_AND_INTS: &[Prim] = &[Bool, I8, I16, I32, I64, U8, U16, U32, U64];
const FLOATS: &[Prim] = &[F32, F64];

/// The argument a primitive gives a trait that takes one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rhs {
    /// The trait has no parameters.
    None,
    /// The primitive itself, as in `Add(i32)` for `i32`.
    Same,
    /// Any integer type, as in `Shl(u8)` for `i64`.
    AnyInt,
}

/// Which primitives implement each trait, and with what argument. `str`
/// implements `Eq` and `Ord` through impls in `core`, so it is not
/// listed.
#[rustfmt::skip]
const PRIMS: &[(&str, Rhs, &[Prim])] = &[
    ("Eq",     Rhs::None,   COMPARABLE),
    ("Hash",   Rhs::None,   COMPARABLE),
    ("Ord",    Rhs::None,   COMPARABLE),
    ("Add",    Rhs::Same,   NUMBERS),
    ("Sub",    Rhs::Same,   NUMBERS),
    ("Mul",    Rhs::Same,   NUMBERS),
    ("Div",    Rhs::Same,   NUMBERS),
    ("Rem",    Rhs::Same,   NUMBERS),
    ("Neg",    Rhs::None,   SIGNED_AND_FLOATS),
    ("BitAnd", Rhs::Same,   BOOL_AND_INTS),
    ("BitOr",  Rhs::Same,   BOOL_AND_INTS),
    ("BitXor", Rhs::Same,   BOOL_AND_INTS),
    ("BitNot", Rhs::None,   INTS),
    ("Shl",    Rhs::AnyInt, INTS),
    ("Shr",    Rhs::AnyInt, INTS),
    ("Int",    Rhs::None,   INTS),
    ("Float",  Rhs::None,   FLOATS),
];

/// A built-in compound type, grouped by how it implements a trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    /// `?T`; `null` is less than every value.
    Optional,
    /// `[T; N]`, compared element by element.
    Array,
    /// `[T]`, compared element by element, then by length.
    Slice,
    /// An anonymous `struct { ... }`, compared field by field in order,
    /// and empty when each of its fields is.
    Tuple,
    /// A plain enum, named or anonymous, compared by backing value.
    Enum,
    /// `*raw T`, compared by address.
    Raw,
}

use Shape::*;

/// Which shapes implement each trait. A shape with element types, such as
/// `?T`, implements the trait only when every element type does.
#[rustfmt::skip]
const SHAPES: &[(&str, &[Shape])] = &[
    ("Eq",    &[Optional, Array, Slice, Tuple, Enum, Raw]),
    ("Ord",   &[Optional, Array, Slice, Tuple, Enum]),
    ("Hash",  &[Optional, Array, Slice, Tuple, Enum]),
    ("Empty", &[Tuple]),
];

/// The traits whose implementations here run a function written in
/// `core` rather than code the compiler emits: the function the row picks
/// from the items the compiler names (`lang`), called with `Self` and then
/// the method's own generic arguments.
#[rustfmt::skip]
const BODIES: &[(&str, fn(&LangItems) -> DefId)] = &[
    ("Hash", |lang| lang.hash_builtin),
];

/// The core traits the compiler implements for some type, by name, each
/// once: those whose methods MIR lowering writes itself, and those that
/// run a function of `core` (`body`).
pub fn traits() -> Vec<&'static str> {
    let mut names: Vec<&'static str> = Vec::new();
    for name in PRIMS
        .iter()
        .map(|&(name, _, _)| name)
        .chain(SHAPES.iter().map(|&(name, _)| name))
    {
        if !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

/// How `prim` implements the core trait `name`, or `None` if it does not.
pub fn prim_impl(name: &str, prim: Prim) -> Option<Rhs> {
    PRIMS
        .iter()
        .find(|(trait_name, _, prims)| (*trait_name == name) && prims.contains(&prim))
        .map(|&(_, rhs, _)| rhs)
}

/// Whether the shape implements the core trait `name`, given that its
/// element types do.
pub fn shape_implements(name: &str, shape: Shape) -> bool {
    SHAPES
        .iter()
        .any(|(trait_name, shapes)| (*trait_name == name) && shapes.contains(&shape))
}

/// The function in `core` that implements the core trait `name` for
/// the types in these tables, if it is written in Hexlang.
pub fn body(name: &str, lang: &LangItems) -> Option<DefId> {
    BODIES
        .iter()
        .find(|(trait_name, _)| *trait_name == name)
        .map(|&(_, body)| body(lang))
}

/// The shape of `ty` and its element types, or `None` if it is not one of
/// the shapes above.
pub fn shape_of(db: &Db, ty: TyId) -> Option<(Shape, Vec<TyId>)> {
    Some(match db.types.kind(ty) {
        TyKind::Optional(elem) => (Optional, vec![elem]),
        TyKind::Array(elem, _) => (Array, vec![elem]),
        TyKind::Slice(elem) => (Slice, vec![elem]),
        TyKind::Record { union: false, fields } => (Tuple, db.types.list(fields).iter().map(|&(_, ty)| ty).collect()),
        TyKind::Enum { .. } => (Enum, Vec::new()),
        TyKind::Named { def, .. } if db.def(def).kind == DefKind::Enum => (Enum, Vec::new()),
        TyKind::Raw(_) => (Raw, Vec::new()),
        _ => return None,
    })
}
