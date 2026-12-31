//! What the interpreter needs to know of each type, worked out once.

use std::rc::Rc;

use hex_syntax::list::List;

use super::{Run, Stop, Why, values::cut};
use crate::{
    db::Db,
    mir::glue,
    resolve::DefKind,
    types::{
        kinds,
        layout::{Layout, NoLayout},
        ty::{TraitRefId, TyId, TyKind},
    },
};

/// How values of a type are read and written.
#[derive(Clone, Debug)]
pub enum Form {
    /// Nothing is stored, and a value may be read without one being written:
    /// `void` and `never`.
    Void,
    Int {
        signed: bool,
        bits: u32,
    },
    Bool,
    Char,
    /// An `f32` or an `f64`.
    Float,
    /// A pointer to a type of a fixed size, which is this one.
    Thin(TyId),
    /// A pointer to a slice or a `str`, and how many elements it has.
    Wide(TyId),
    /// A pointer to an `any(...)`, and a vtable for each of the traits.
    Object {
        to: TyId,
        traits: List<TraitRefId>,
    },
    Fn,
    /// A struct, a tuple, or a closure.
    Struct,
    /// With the lowest bit and the width of each field.
    Packed(Vec<Bits>),
    /// A union with a tag.
    Union(Tags),
    /// The bytes of a raw union, which may be anything
    Raw,
    Array {
        elem: Rc<Info>,
        len: u64,
    },
    /// The lanes are where the elements of an array would be.
    Vector {
        lane: Rc<Info>,
        len: u64,
    },
    // What is only behind a pointer.
    Slice(Rc<Info>),
    Str,
    Any,
    /// What has no value at run time
    Other,
}

/// Some bits of an integer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bits {
    pub from: u32,
    pub width: u32,
}

/// The tag of a union.
#[derive(Clone, Debug)]
pub struct Tags {
    /// Its type, an integer.
    pub signed: bool,
    pub bits: u32,
    /// The tag of each variant, as it is stored.
    pub values: Vec<u64>,
    /// The variant without a value and the other of an `Option`.
    pub none: u32,
    pub some: u32,
    /// It may hold a value that no variant has.
    pub is_open: bool,
}

#[derive(Debug)]
pub struct Info {
    pub ty: TyId,
    /// 0 for a type of no fixed size.
    pub size: u64,
    pub align: u64,
    pub form: Form,
    pub layout: Option<Rc<Layout>>,
}

impl Info {
    /// Whether a value is a number of at most eight bytes.
    pub fn is_number(&self) -> bool {
        matches!(self.form, Form::Int { .. } | Form::Bool | Form::Char | Form::Float)
    }

    /// Whether a value is a number or a pointer, which registers can hold.
    pub fn is_word(&self) -> bool {
        let is_pointer = matches!(
            self.form,
            Form::Thin(_) | Form::Wide(_) | Form::Object { .. } | Form::Fn
        );
        is_pointer || self.is_number()
    }

    pub fn offset(&self, part: u32) -> u64 {
        let offsets = self.layout.as_ref().map(|layout| &layout.offsets);
        offsets
            .and_then(|offsets| offsets.get(part as usize))
            .copied()
            .unwrap_or(0)
    }
}

/// What is known of `ty`, which is of an instance.
pub fn info(db: &mut Db, ty: TyId) -> Run<Rc<Info>> {
    if let Some(known) = db.eval.infos.get(&ty) {
        return Ok(known.clone());
    }
    let layout = match db.layout(ty) {
        Ok(layout) => Some(layout),
        Err(NoLayout::Unsized(own)) if own == ty => None,
        Err(NoLayout::TooLarge(ty)) => return Err(Why::TooLarge(db.show(ty)).into()),
        Err(NoLayout::Open(own)) if own == ty => return Err(Why::NotYet(db.show(ty)).into()),
        Err(_) => return Err(Stop::Failed),
    };
    let form = form(db, ty)?;
    let found = Rc::new(Info {
        ty,
        size: layout.as_ref().map_or(0, |layout| layout.size),
        align: layout.as_ref().map_or(1, |layout| layout.align),
        form,
        layout,
    });
    db.eval.infos.insert(ty, found.clone());
    Ok(found)
}

fn form(db: &mut Db, ty: TyId) -> Run<Form> {
    Ok(match db.types.kind(ty) {
        TyKind::Void | TyKind::Never => Form::Void,
        TyKind::Bool => Form::Bool,
        TyKind::Char => Form::Char,
        TyKind::Int { signed, bits } => Form::Int { signed, bits: bits.into() },
        TyKind::Size { signed } => Form::Int { signed, bits: db.target().word_bits() },
        // The number of its `TyId`, or of the `DefId` of the module.
        TyKind::Type(_) | TyKind::Module => Form::Int { signed: false, bits: 64 },
        TyKind::Float { .. } => Form::Float,
        TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => match db.types.kind(to) {
            TyKind::Slice(_) | TyKind::Str => Form::Wide(to),
            TyKind::Any { traits, .. } => Form::Object { to, traits },
            _ => Form::Thin(to),
        },
        TyKind::Fn { .. } => Form::Fn,
        TyKind::Array(elem, len) => {
            let len = db.types.value(len).as_constant().unwrap_or(0);
            Form::Array { elem: info(db, elem)?, len: len as u64 }
        }
        TyKind::Simd(lane, len) => {
            let len = db.types.value(len).as_constant().unwrap_or(0);
            Form::Vector { lane: info(db, lane)?, len: len as u64 }
        }
        TyKind::Pattern { base, .. } => form(db, base)?,
        TyKind::Slice(elem) => Form::Slice(info(db, elem)?),
        TyKind::Str => Form::Str,
        TyKind::Any { .. } => Form::Any,
        TyKind::Record { union, .. } => match union {
            true => Form::Union(tags(db, ty, false)?),
            false => Form::Struct,
        },
        TyKind::Closure { .. } | TyKind::FnDef { .. } => Form::Struct,
        TyKind::Named { def, .. } if db.def(def).kind == DefKind::Struct => {
            if db.fields(def).backing.is_some() {
                let mut from = 0;
                let mut bits = Vec::new();
                for &field in db.held(ty).iter() {
                    let width = kinds::packed_width(db, field).unwrap_or(0);
                    bits.push(Bits { from, width });
                    from += width;
                }
                Form::Packed(bits)
            } else {
                Form::Struct
            }
        }
        TyKind::Named { def, .. } if db.def(def).kind == DefKind::Union => match db.fields(def).raw {
            true => Form::Raw,
            false => {
                let is_open = db.fields(def).open;
                Form::Union(tags(db, ty, is_open)?)
            }
        },
        _ => Form::Other,
    })
}

fn tags(db: &mut Db, ty: TyId, is_open: bool) -> Run<Tags> {
    let (tag, values) = glue::tags(db, ty);
    let tag = info(db, tag)?;
    let Form::Int { signed, bits } = tag.form else { return Err(Stop::Failed) };
    let held = db.held(ty);
    let is_first = held.first().is_some_and(|&ty| db.types.kind(ty) == TyKind::Void);
    Ok(Tags {
        signed,
        bits,
        values: values.into_iter().map(|value| cut(value as u64, tag.size)).collect(),
        none: u32::from(!is_first),
        some: u32::from(is_first),
        is_open,
    })
}
