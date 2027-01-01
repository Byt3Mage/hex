//! What a value is made of in a shader. A value of a thread is in no memory with addresses, so
//! each number in it has a variable of its own: a leaf of its type. For an array of structs, that
//! is one array for each number of the struct.
//!
//! In memory of the GPU, a value is laid out as everywhere (`eval::info`).

use std::rc::Rc;

use super::module::Ty;
use crate::{
    db::Db,
    eval::info::{Form, Info, Tags, info},
    types::{
        layout::Tag,
        ty::{TyId, TyKind},
    },
};

/// An integer type of the program. One of less than 32 bits is kept as 32 of them, and one of up
/// to 64 as 64, with its sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Int {
    pub signed: bool,
    pub bits: u32,
    /// How many it has in memory
    pub bytes: u64,
}

impl Int {
    pub const U32: Int = Int { signed: false, bits: 32, bytes: 4 };

    pub fn ty(self) -> Ty {
        if self.bytes == 8 { Ty::U64 } else { Ty::U32 }
    }

    /// Whether every value that it is kept in is one of the type
    pub fn is_whole(self) -> bool {
        self.bits == (8 * self.ty().bytes())
    }

    pub fn least(self) -> i128 {
        if self.signed { -(1 << (self.bits - 1)) } else { 0 }
    }

    pub fn most(self) -> i128 {
        (1 << (self.bits - u32::from(self.signed))) - 1
    }

    /// The lowest bits of `value`, as they are kept
    pub fn kept(self, value: u64) -> u64 {
        let up = 64 - self.bits;
        match self.signed {
            true => (((value << up) as i64) >> up) as u64,
            false => (value << up) >> up,
        }
    }
}

/// What a leaf holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Bool,
    Int(Int),
    /// `F32` or `F64`
    Float(Ty),
    /// Where something is: an address, or an index into a variable
    Pointer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leaf {
    pub kind: Kind,
    /// How many there are, for what is in an array, or in arrays in arrays
    pub count: u32,
}

#[derive(Debug)]
pub struct Shape {
    pub info: Rc<Info>,
    /// The tag of a union is the first one.
    pub leaves: Vec<Leaf>,
    /// The types of the fields, or of what the variants hold
    pub held: Rc<[TyId]>,
    /// The first leaf of each of them
    pub parts: Vec<u32>,
}

/// How the variant of a union is told where it has addresses
#[derive(Clone, Copy, Debug)]
pub enum Told {
    /// There is only one.
    Never,
    /// By an integer at its start
    Stored(Int),
    /// By a value of these bytes, which stands for `.none`
    Unused { offset: u64, bytes: u64, none: u64 },
}

impl Shape {
    /// What a value is, when it is one number or one address
    pub fn kind(&self) -> Option<Kind> {
        match self.info.form {
            Form::Int { signed, bits } => Some(Kind::Int(Int { signed, bits, bytes: self.info.size })),
            Form::Bool => Some(Kind::Bool),
            Form::Char => Some(Kind::Int(Int::U32)),
            Form::Float if self.info.size == 8 => Some(Kind::Float(Ty::F64)),
            Form::Float => Some(Kind::Float(Ty::F32)),
            Form::Thin(_) | Form::Wide(_) => Some(Kind::Pointer),
            _ => None,
        }
    }

    pub fn told(&self, tags: &Tags) -> Told {
        match self.info.layout.as_ref().and_then(|layout| layout.tag.as_ref()) {
            Some(&Tag::Unused { offset, bytes, none }) => Told::Unused { offset, bytes, none },
            Some(&Tag::Stored { bytes, .. }) if bytes > 0 => {
                Told::Stored(Int { signed: tags.signed, bits: tags.bits, bytes })
            }
            _ => Told::Never,
        }
    }

    /// The type of the tag as the program has it
    pub fn tag(tags: &Tags) -> Int {
        Int {
            signed: tags.signed,
            bits: tags.bits,
            bytes: u64::from(tags.bits.div_ceil(8)).next_power_of_two(),
        }
    }
}

/// What is known of `ty`, or why a shader cannot have it.
pub fn shape(db: &mut Db, ty: TyId) -> Result<Shape, String> {
    let info = info(db, ty).map_err(|_| format!("a shader cannot have a `{}`", db.show(ty)))?;
    let one = |kind: Kind| vec![Leaf { kind, count: 1 }];
    let mut shape = Shape {
        info: info.clone(),
        leaves: Vec::new(),
        held: Rc::from([]),
        parts: Vec::new(),
    };
    if let Some(kind) = shape.kind() {
        shape.leaves = one(kind);
        if let Form::Wide(_) = info.form {
            shape.leaves.push(Leaf { kind: Kind::Int(Int::U32), count: 1 });
        }
        return Ok(shape);
    }
    match &info.form {
        // A function is known at compile time.
        Form::Void | Form::Fn | Form::Slice(_) | Form::Str | Form::Any | Form::Other => {}
        Form::Array { elem, len } | Form::Vector { lane: elem, len } => {
            let len = u32::try_from(*len).map_err(|_| format!("`{}` is too large for a shader", db.show(ty)))?;
            for leaf in self::shape(db, elem.ty)?.leaves {
                let count = leaf.count.checked_mul(len);
                let count = count.ok_or_else(|| format!("`{}` is too large for a shader", db.show(ty)))?;
                if count > 0 {
                    shape.leaves.push(Leaf { count, ..leaf });
                }
            }
        }
        Form::Union(tags) => {
            if !matches!(shape.told(tags), Told::Never) {
                shape.leaves = one(Kind::Int(Shape::tag(tags)));
            }
            with_parts(db, &mut shape)?;
        }
        Form::Raw => {
            with_parts(db, &mut shape)?;
            let mut with_leaves = 0;
            for &held in shape.held.iter() {
                with_leaves += u32::from(!self::shape(db, held)?.leaves.is_empty());
            }
            if with_leaves > 1 {
                return Err(format!(
                    "a shader cannot have the raw union `{}`, since more than one of its fields takes memory",
                    db.show(ty)
                ));
            }
        }
        Form::Struct | Form::Packed(_) => with_parts(db, &mut shape)?,
        Form::Object { .. } => {
            return Err(format!(
                "a shader cannot have a `{}`, whose functions are only known as it runs",
                db.show(ty)
            ));
        }
        Form::Int { .. } | Form::Bool | Form::Char | Form::Float | Form::Thin(_) | Form::Wide(_) => {}
    }
    Ok(shape)
}

fn with_parts(db: &mut Db, shape: &mut Shape) -> Result<(), String> {
    shape.held = db.held(shape.info.ty);
    for &held in shape.held.clone().iter() {
        shape.parts.push(shape.leaves.len() as u32);
        shape.leaves.extend(self::shape(db, held)?.leaves);
    }
    Ok(())
}

/// The type in `ty`, or itself, whose values cannot be in memory that the CPU and the GPU share (spec
/// 14.9.13), and why
pub fn not_shared(db: &mut Db, ty: TyId) -> Option<(TyId, &'static str)> {
    match db.types.kind(ty) {
        TyKind::Size { .. } => Some((ty, "its size is not the same on both")),
        TyKind::Ref { .. } | TyKind::Raw { .. } | TyKind::Own(_) | TyKind::Fn { .. } => Some((
            ty,
            "it leads nowhere on the other side; an address of the GPU is a `Ptr`",
        )),
        TyKind::Pattern { base, .. } => not_shared(db, base),
        TyKind::Array(elem, _) | TyKind::Slice(elem) | TyKind::Simd(elem, _) => not_shared(db, elem),
        TyKind::Named { .. } | TyKind::Record { .. } | TyKind::Closure { .. } => {
            let held = db.held(ty);
            held.iter().find_map(|&held| not_shared(db, held))
        }
        _ => None,
    }
}

/// Whether the type is made of `Uninit`s, which need no value
pub fn is_blank(db: &mut Db, ty: TyId) -> bool {
    match db.types.kind(ty) {
        TyKind::Array(elem, _) => is_blank(db, elem),
        TyKind::Named { def, .. } => db.core_name(def) == Some("Uninit"),
        _ => false,
    }
}

/// The type of a part of a value of the type `ty` that may be none when every number in it is 0.
/// Which variant of a union that would be says nothing, so it is none of any.
pub fn not_zero(db: &mut Db, ty: TyId) -> Option<TyId> {
    match db.types.kind(ty) {
        TyKind::Void
        | TyKind::Bool
        | TyKind::Char
        | TyKind::Int { .. }
        | TyKind::Size { .. }
        | TyKind::Float { .. } => None,
        TyKind::Pattern { set, .. } if db.types.holds(set, 0) == Some(true) => None,
        TyKind::Array(elem, _) | TyKind::Simd(elem, _) => not_zero(db, elem),
        TyKind::Named { .. } | TyKind::Record { .. } | TyKind::Closure { .. } => {
            let own = info(db, ty).ok()?;
            match own.form {
                Form::Raw => None,
                Form::Struct | Form::Packed(_) => {
                    let held = db.held(ty);
                    held.iter().find_map(|&held| not_zero(db, held))
                }
                _ => Some(ty),
            }
        }
        _ => Some(ty),
    }
}
