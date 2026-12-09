//! How a value is spread across registers. A register holds one scalar,
//! kept normalized: a signed integer sign-extended to 64 bits, an unsigned
//! one, a `bool`, a `char` or an `f32`'s bits zero-extended. Aggregates
//! hold one part per field or word, in order, and a union or tagged
//! optional holds its tag in its first register and each variant's
//! payload from the second register on.
//!
//! Every representation also records where each part lives in memory, by
//! the type's layout, so a value moves between registers and memory one
//! scalar at a time. A value the ABI passes in memory (`Layout::words` is
//! `None`) has no representation: its form is `Form::Memory`, and it is
//! never held in registers and is passed by address. Every `Repr` is a
//! register form, so each has a width.

use std::rc::Rc;

use crate::{
    db::Db,
    index::IdMap,
    layout::{LayoutKind, OptionalRepr, Scalar, is_unsized},
    mir::types,
    sema::ty::{TyId, TyKind},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Repr {
    /// No bytes: `void`, `never`, an empty struct.
    Zero,
    /// One register. `traced` marks a heap address the collector follows,
    /// which a store into heap memory protects with a write barrier.
    Scalar { scalar: Scalar, traced: bool },
    /// A struct, tuple, closure, array, fat reference, `List` or `String`:
    /// one part per field or word, in order. `width` and `traced` are
    /// worked out from the parts once, by `Repr::parts`, since a
    /// representation nests as deep as its type.
    Parts {
        parts: Box<[Part]>,
        width: u8,
        traced: bool,
    },
    /// A union or tagged optional: the `u32` tag in the first register,
    /// then the active variant's payload laid out by that variant's own
    /// representation from the second register on.
    Union {
        /// Offsets in memory of the tag and of the payload.
        tag_at: u64,
        payload_at: u64,
        variants: Box<[Rc<Repr>]>,
        /// Worked out from the variants once, by `Repr::union`.
        width: u8,
        traced: bool,
    },
}

/// How a value of a type is held: in registers, laid out by its
/// representation, or only in memory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Form {
    /// Never held in registers; passed by address.
    Memory,
    Regs(Rc<Repr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    /// The part's first register, counted from the value's first.
    pub reg: u8,
    /// The part's offset in memory, counted from the value's start.
    pub offset: u64,
    pub repr: Rc<Repr>,
}

impl Repr {
    /// An aggregate of `parts`.
    pub fn parts(parts: Box<[Part]>) -> Repr {
        let width = parts.iter().map(|part| part.reg + part.repr.width()).max().unwrap_or(0);
        let traced = parts.iter().any(|part| part.repr.traced());
        Repr::Parts { parts, width, traced }
    }

    /// A union or tagged optional with its tag and payload at `tag_at` and
    /// `payload_at` in memory.
    pub fn union(tag_at: u64, payload_at: u64, variants: Box<[Rc<Repr>]>) -> Repr {
        let width = 1 + variants.iter().map(|variant| variant.width()).max().unwrap_or(0);
        let traced = variants.iter().any(|variant| variant.traced());
        Repr::Union { tag_at, payload_at, variants, width, traced }
    }

    /// How many registers the value occupies; 0 for `Zero`.
    pub fn width(&self) -> u8 {
        match self {
            Repr::Zero => 0,
            Repr::Scalar { .. } => 1,
            Repr::Parts { width, .. } | Repr::Union { width, .. } => *width,
        }
    }

    /// Whether the value holds a heap address anywhere, a union's
    /// variants included, so storing it into heap memory needs a barrier.
    pub fn traced(&self) -> bool {
        match self {
            Repr::Zero => false,
            Repr::Scalar { traced, .. } => *traced,
            Repr::Parts { traced, .. } | Repr::Union { traced, .. } => *traced,
        }
    }
}

impl Form {
    /// The registers the value occupies; none for a value in memory.
    pub fn width(&self) -> u8 {
        match self {
            Form::Memory => 0,
            Form::Regs(repr) => repr.width(),
        }
    }

    /// Whether the value may hold a heap address: a value in memory is
    /// taken to, since its bytes are moved whole.
    pub fn traced(&self) -> bool {
        match self {
            Form::Memory => true,
            Form::Regs(repr) => repr.traced(),
        }
    }

    /// Whether the value has no bytes.
    pub fn is_zero(&self) -> bool {
        matches!(self, Form::Regs(repr) if **repr == Repr::Zero)
    }
}

/// The form of every type asked for, each computed once.
#[derive(Default)]
pub struct Reprs {
    map: IdMap<TyId, Form>,
}

impl Reprs {
    /// The form of a value of the sized, monomorphic type `ty`.
    pub fn of(&mut self, db: &mut Db, ty: TyId) -> Form {
        if let Some(form) = self.map.get(&ty) {
            return form.clone();
        }
        // A representation is built from its parts' and nests as deep as
        // its type.
        let form = crate::stack::deep(|| self.compute(db, ty));
        self.map.insert(ty, form.clone());
        form
    }

    fn compute(&mut self, db: &mut Db, ty: TyId) -> Form {
        let layout = db.layout(ty);
        let repr = match layout.words {
            None => return Form::Memory,
            Some(0) => Repr::Zero,
            Some(_) => match &layout.kind {
                LayoutKind::Zero => Repr::Zero,
                LayoutKind::Scalar(scalar) => Repr::Scalar { scalar: *scalar, traced: !layout.trace.is_empty() },
                LayoutKind::Optional(OptionalRepr::Null) => match db.types.kind(ty) {
                    TyKind::Optional(inner) => Rc::unwrap_or_clone(self.part(db, inner)),
                    _ => refused(db, "an optional layout belongs to a type that is not optional"),
                },
                LayoutKind::Optional(OptionalRepr::Tagged(at)) | LayoutKind::Union(at) => {
                    let variants = at.variants.iter().map(|&variant| self.part(db, variant)).collect();
                    Repr::union(at.tag, at.payload, variants)
                }
                LayoutKind::Array { elem, stride, count } => {
                    let elem_repr = self.part(db, *elem);
                    let width = elem_repr.width();
                    // The array is held in registers, so its `count *
                    // width` registers number at most 255.
                    let parts = (0..*count).map(|index| Part {
                        reg: (index as u8).wrapping_mul(width),
                        offset: index * stride,
                        repr: elem_repr.clone(),
                    });
                    Repr::parts(parts.collect())
                }
                LayoutKind::Fields(offsets) => {
                    let mut reg = 0u8;
                    let parts = self
                        .field_reprs(db, ty)
                        .into_iter()
                        .zip(offsets.iter())
                        .map(|(repr, &offset)| {
                            let part = Part { reg, offset, repr };
                            reg = reg.wrapping_add(part.repr.width());
                            part
                        });
                    Repr::parts(parts.collect())
                }
            },
        };
        Form::Regs(Rc::new(repr))
    }

    /// The representation of a part, a field, element or variant, of a
    /// value held in registers. The ABI holds a struct, union or array in
    /// registers only when each of its parts is (`hex_vm::abi::Fields`,
    /// `Variants` and `Form::array`, which give `None` once any part's
    /// words are `None`), and every layout is made by those rules
    /// (`layout`), so a part in memory is a layout that broke them.
    fn part(&mut self, db: &mut Db, ty: TyId) -> Rc<Repr> {
        match self.of(db, ty) {
            Form::Regs(repr) => repr,
            Form::Memory => Rc::new(refused(db, "a part of a value held in registers is held in memory")),
        }
    }

    /// The representation of each field or word of a `Fields` layout, in
    /// order.
    fn field_reprs(&mut self, db: &mut Db, ty: TyId) -> Vec<Rc<Repr>> {
        let word = |traced: bool| Rc::new(Repr::Scalar { scalar: Scalar::Address, traced });
        let count = || {
            Rc::new(Repr::Scalar {
                scalar: Scalar::Int { bytes: 8, signed: false },
                traced: false,
            })
        };
        match db.types.kind(ty) {
            // A reference to a slice or `str` is its data address and length;
            // a reference to `any` is its data address and its vtables',
            // which are static data and never traced.
            TyKind::Ref { to, .. } | TyKind::Raw(to) if is_unsized(db, to) => {
                let traced = matches!(db.types.kind(ty), TyKind::Ref { .. });
                let mut words = vec![word(traced)];
                match db.types.kind(to) {
                    TyKind::Any(traits) => {
                        words.extend((0..crate::layout::vtable_count(traits)).map(|_| word(false)));
                    }
                    _ => words.push(count()),
                }
                words
            }
            _ => match types::fields(db, ty) {
                Some((fields, _)) => fields.into_iter().map(|field| self.part(db, field)).collect(),
                // `layout` gives a `Fields` layout only to a reference to an
                // unsized type and to a type with fields.
                None => vec![Rc::new(refused(
                    db,
                    "a `Fields` layout belongs to a type with no fields",
                ))],
            },
        }
    }
}

/// The representation given for a layout that breaks the rules it is made
/// by: the break is kept as an internal error, which stops the compile, and
/// the representation with no registers stands in for the code that
/// follows, which is never written (as `layout::refused` does).
fn refused(db: &mut Db, what: &'static str) -> Repr {
    let _ = db.internal_error(crate::diagnostics::Diagnostic::internal(None, what));
    Repr::Zero
}
