//! What the interpreter needs to know of each type and each place, worked out
//! once.

use std::rc::Rc;

use hex_syntax::{index::Idx, list::List};

use super::{
    Run, Stop, Undefined, Why,
    values::{self, Given, cut},
};
use crate::{
    db::Db,
    mir::{
        LocalId, PlaceId, Step, glue,
        instance::{Code, Instance},
    },
    resolve::{DefId, DefKind},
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
    // What is only behind a pointer.
    Slice(Rc<Info>),
    Str,
    Any,
    /// Vectors, and what has no value at run time.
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

    pub fn offset(&self, part: u32) -> u64 {
        let offsets = self.layout.as_ref().map(|layout| &layout.offsets);
        offsets
            .and_then(|offsets| offsets.get(part as usize))
            .copied()
            .unwrap_or(0)
    }
}

/// How a place is found.
#[derive(Clone, Copy, Debug)]
pub enum Route {
    /// So many bytes into the local.
    Local {
        local: LocalId,
        at: u64,
    },
    Static(DefId),
    /// So many bytes into the other place.
    Part {
        parent: PlaceId,
        at: u64,
    },
    /// A field of a packed struct.
    Bits {
        parent: PlaceId,
        bits: Bits,
    },
    Deref {
        parent: PlaceId,
    },
    /// An element of an array or a slice, each of `size` bytes.
    Index {
        parent: PlaceId,
        index: LocalId,
        size: u64,
    },
    Range {
        parent: PlaceId,
        start: LocalId,
        end: LocalId,
        size: u64,
    },
    /// The parts of a slice whose length tells where they are.
    FromStart {
        parent: PlaceId,
        index: u32,
        size: u64,
    },
    FromEnd {
        parent: PlaceId,
        back: u32,
        size: u64,
    },
    Middle {
        parent: PlaceId,
        front: u32,
        back: u32,
        size: u64,
    },
}

/// An instance, with what is known of its types and its places.
pub struct Ready {
    pub instance: Rc<Instance>,
    /// By the slot of the type.
    pub infos: Vec<Rc<Info>>,
    pub routes: Vec<Route>,
    pub consts: Vec<Constant>,
}

/// A constant of an instance.
pub struct Constant {
    pub info: Rc<Info>,
    /// Its value, when that is written in the instance.
    pub given: Option<Given>,
}

impl Ready {
    pub fn local(&self, local: usize) -> &Rc<Info> {
        &self.infos[self.instance.body().locals[local].ty.index()]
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
        TyKind::Size { signed } => Form::Int { signed, bits: 64 },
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

/// The instance that `code` names, with what is known of it.
pub fn ready(db: &mut Db, code: Code) -> Run<Rc<Ready>> {
    if let Some(known) = db.eval.ready.get(&code) {
        return Ok(known.clone());
    }
    let instance = db.instance(code).ok_or(Stop::Failed)?;
    let mut infos = Vec::with_capacity(instance.tables.tys.len());
    for &ty in &instance.tables.tys {
        infos.push(info(db, ty)?);
    }
    let routes = routes(&instance, &infos)?;
    let mut consts = Vec::with_capacity(instance.tables.consts.len());
    for own in &instance.tables.consts {
        let info = info(db, own.ty)?;
        let given = values::written(own.kind, &info);
        consts.push(Constant { info, given });
    }
    let found = Rc::new(Ready { instance, infos, routes, consts });
    db.eval.ready.insert(code, found.clone());
    Ok(found)
}

fn routes(instance: &Instance, infos: &[Rc<Info>]) -> Run<Vec<Route>> {
    let body = instance.body();
    let mut out: Vec<Route> = Vec::with_capacity(body.places.len());
    for place in &body.places {
        let Some(parent) = place.parent else {
            out.push(match place.step {
                Step::Local(local) => Route::Local { local, at: 0 },
                Step::Static(def) => Route::Static(def),
                _ => unreachable!("only a local and a static stand alone"),
            });
            continue;
        };
        let size = infos[place.ty.index()].size;
        let above = &infos[body[parent].ty.index()];
        let array = match above.form {
            Form::Array { len, .. } => Some(len),
            _ => None,
        };
        // The elements of a range are of the size of one, not of the range.
        let elem = match &above.form {
            Form::Array { elem, .. } | Form::Slice(elem) => elem.size,
            Form::Str => 1,
            _ => size,
        };
        let part = |at: u64| match out[parent.index()] {
            Route::Local { local, at: before } => Route::Local { local, at: before + at },
            Route::Part { parent, at: before } => Route::Part { parent, at: before + at },
            _ => Route::Part { parent, at },
        };
        let route = match place.step {
            Step::Field(index) | Step::Payload(index) => match &above.form {
                Form::Packed(bits) => Route::Bits { parent, bits: bits[index as usize] },
                _ => part(above.offset(index)),
            },
            Step::Deref => Route::Deref { parent },
            Step::Index(index) => Route::Index { parent, index, size: elem },
            Step::Range { start, end } => Route::Range { parent, start, end, size: elem },
            Step::FromStart(index) => match array {
                Some(len) if u64::from(index) < len => part(u64::from(index) * elem),
                Some(_) => return Err(Undefined::Unchecked.into()),
                None => Route::FromStart { parent, index, size: elem },
            },
            Step::FromEnd { back, .. } => match array {
                Some(len) => part(len.saturating_sub(back.into()) * elem),
                None => Route::FromEnd { parent, back, size: elem },
            },
            Step::Middle { front, back } => match array {
                Some(_) => part(u64::from(front) * elem),
                None => Route::Middle { parent, front, back, size: elem },
            },
            Step::Local(_) | Step::Static(_) => unreachable!("a local has no parent"),
        };
        out.push(route);
    }
    Ok(out)
}
