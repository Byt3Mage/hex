//! The core traits the compiler implements itself, for types that cannot
//! have impls written for them: the primitives, and built-in compound
//! types such as `?T` and `[T; N]`.
//!
//! Traits are named by their name at the root of `core.tks`. Every row
//! here is a fact `core.tks` does not state, so an impl written for the
//! same trait and type is rejected as a conflict.
//!
//! Two traits are not in these tables because they are rules rather than
//! lists: `Copy` and `Move` (see `traits::copy`), and `Call` for function
//! types (see `traits::solve`).
//!
//! What the operations mean is up to MIR lowering: integer `==` and `<`
//! compare values, float `==` and `<` are IEEE comparisons, and float
//! `Ord::cmp` uses the IEEE total order, so sorting always gets an answer.
//!
//! # How to add a row
//!
//! To make primitives implement a core trait, add a row to `PRIMS` naming
//! the trait and the primitives, using the groups below or a list of your
//! own. To make a built-in compound type implement one, add the `Shape` to
//! the trait's row in `SHAPES`; a new kind of shape also needs a case in
//! `shape_of`. The trait must exist in `core.tks`, and lowering must know
//! how to emit its operations for the new types.

use crate::{
    db::Db,
    resolve::DefKind,
    sema::ty::{
        Prim::{self, *},
        TyId, TyKind,
    },
};

const INTS: &[Prim] = &[I8, I16, I32, I64, U8, U16, U32, U64];
const NUMBERS: &[Prim] = &[I8, I16, I32, I64, U8, U16, U32, U64, F32, F64];
const SIGNED_AND_FLOATS: &[Prim] = &[I8, I16, I32, I64, F32, F64];

/// Primitives that compare: `false < true`, characters by code point.
const COMPARABLE: &[Prim] = &[Bool, Char, I8, I16, I32, I64, U8, U16, U32, U64, F32, F64];
const BOOL_AND_INTS: &[Prim] = &[Bool, I8, I16, I32, I64, U8, U16, U32, U64];

/// Which primitives implement each trait. `str` implements `Eq` and `Ord`
/// through impls in `core.tks`, so it is not listed.
#[rustfmt::skip]
const PRIMS: &[(&str, &[Prim])] = &[
    ("Eq",     COMPARABLE),
    ("Ord",    COMPARABLE),
    ("Add",    NUMBERS),
    ("Sub",    NUMBERS),
    ("Mul",    NUMBERS),
    ("Div",    NUMBERS),
    ("Rem",    NUMBERS),
    ("Neg",    SIGNED_AND_FLOATS),
    ("BitAnd", BOOL_AND_INTS),
    ("BitOr",  BOOL_AND_INTS),
    ("BitXor", BOOL_AND_INTS),
    ("BitNot", INTS),
    ("Shl",    INTS),
    ("Shr",    INTS),
    ("Int",    INTS),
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
    /// An anonymous `struct { ... }`, compared field by field in order.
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
    ("Eq",  &[Optional, Array, Slice, Tuple, Enum, Raw]),
    ("Ord", &[Optional, Array, Slice, Tuple, Enum]),
];

/// Whether `prim` implements the core trait `name`.
pub fn prim_implements(name: &str, prim: Prim) -> bool {
    PRIMS
        .iter()
        .any(|(trait_name, prims)| *trait_name == name && prims.contains(&prim))
}

/// Whether the shape implements the core trait `name`, given that its
/// element types do.
pub fn shape_implements(name: &str, shape: Shape) -> bool {
    SHAPES
        .iter()
        .any(|(trait_name, shapes)| *trait_name == name && shapes.contains(&shape))
}

/// The shape of `ty` and its element types, or `None` if it is not one of
/// the shapes above.
pub fn shape_of(db: &Db, ty: TyId) -> Option<(Shape, Vec<TyId>)> {
    Some(match db.types.kind(ty).clone() {
        TyKind::Optional(elem) => (Optional, vec![elem]),
        TyKind::Array(elem, _) => (Array, vec![elem]),
        TyKind::Slice(elem) => (Slice, vec![elem]),
        TyKind::Record { union: false, fields } => (Tuple, fields.iter().map(|&(_, ty)| ty).collect()),
        TyKind::Enum { .. } => (Enum, Vec::new()),
        TyKind::Named { def, .. } if db.def(def).kind == DefKind::Enum => (Enum, Vec::new()),
        TyKind::Raw(_) => (Raw, Vec::new()),
        _ => return None,
    })
}
