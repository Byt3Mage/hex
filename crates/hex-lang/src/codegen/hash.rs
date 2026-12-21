//! The 64-bit hashes that must agree between separately compiled modules,
//! written with the VM's ABI (`hex_vm::abi::Tag`):
//!
//! - a function's signature tag, which an export and its importers share,
//!   describes each parameter and the result as the ABI sees it. Structs
//!   (`String` among them), unions, enums, and `str` are described by their
//!   name, so neither `String` nor `str` passes for its bytes; every other
//!   type by its structure. `List(T)` is the one struct described by its
//!   structure, since a generic Rust type cannot write its instances' names;
//! - a vtable's type id is the hash of the type's name, so the same type
//!   has the same id in every module. Each unit lists the ids its code uses
//!   with their names (`Gen::type_id`), and linking refuses two names with
//!   one id.
//!
//! A type's name is its text with every named type written by its full
//! path, such as `game::Box(i32, &game::P)`. Items of `core` are written
//! without the package, as `List(i32)`, `String` and `str` are. Both hashes
//! are written straight into the tag; no text is built.
//!
//! Both are made only for monomorphic types: the signatures of instances
//! and of non-generic functions, and the types of instance bodies, which
//! `mir::verify` checks are concrete. A type that is not, or a `List` that
//! does not take one type, which the checker gives every `List`, is
//! `Malformed`.

use core::fmt::{self, Write};

use hex_vm::abi::{Float, Int, Signature, Tag};

use super::emit::{Emit, Malformed};
use crate::{
    db::Db,
    layout::{has_null_niche, is_unsized},
    resolve::DefId,
    sema::ty::{Arg, Field, List, PolyId, Prim, TraitRefId, TyId, TyKind},
};

/// What a name is written into: a `String` or a `Tag`, whose `write_str`
/// never fails, so writing one never does either: the text written is
/// `str`s and integers, whose formatting never fails.
trait Sink: Write {
    fn put(&mut self, text: &str) {
        let _ = self.write_str(text);
    }

    fn put_fmt(&mut self, args: fmt::Arguments<'_>) {
        let _ = self.write_fmt(args);
    }
}

impl Sink for String {}
impl Sink for Tag {}

/// What a type that is not monomorphic is, met where only monomorphic
/// types are.
const NOT_MONOMORPHIC: Malformed = Malformed("a type that is not monomorphic reaches code generation");

/// The id a vtable carries for its type.
pub fn type_id(db: &Db, ty: TyId) -> Emit<u64> {
    let mut tag = Tag::new();
    name(db, ty, &mut tag)?;
    Ok(tag.value())
}

/// The ABI name `type_id` hashes, such as `game::Box(i32, &game::P)`.
pub fn abi_name(db: &Db, ty: TyId) -> Emit<String> {
    let mut out = String::new();
    text(db, ty, &mut out)?;
    Ok(out)
}

/// The signature tag of a Hexlang function exported or imported between
/// packages: its parameter and result types.
pub fn signature_tag(db: &Db, params: &[TyId], ret: TyId) -> Emit<u64> {
    let mut sig = Signature::new();
    for &param in params {
        describe(db, param, sig.param())?;
    }
    describe(db, ret, sig.result())?;
    Ok(sig.finish())
}

/// The value of a constant array length or value argument.
fn constant(db: &Db, value: PolyId) -> Emit<i128> {
    db.types.poly(value).as_constant().ok_or(NOT_MONOMORPHIC)
}

/// Writes `ty` as the ABI sees it, following `layout`'s rules for what each
/// type is made of.
fn describe(db: &Db, ty: TyId, tag: &mut Tag) -> Emit {
    crate::stack::deep(|| {
        match db.types.kind(ty) {
            // `{ buf: &mut [T], len: int }`, by its structure, as a generic
            // Rust type can describe it.
            TyKind::Named { def, args } if db.core_name(def) == Some("List") => {
                let &[Arg::Ty(elem)] = db.types.list(args) else {
                    return Err(Malformed("a `List` does not take one type"));
                };
                describe(db, elem, tag.struct_of(2).struct_of(2).addr_of().unsized_of())?;
                tag.int(Int::U64).int(Int::I64);
            }
            TyKind::Named { .. } => name(db, ty, tag)?,
            TyKind::Prim(prim) => prim_form(prim, tag),
            TyKind::Ref { to, .. } | TyKind::Raw(to) if is_unsized(db, to) => {
                let words = 1 + crate::layout::meta_words(db, to);
                describe(db, to, tag.struct_of(words).addr_of())?;
                match db.types.kind(to) {
                    // The vtables, static data the ABI knows nothing about.
                    TyKind::Any(_) => {
                        for _ in 1..words {
                            tag.addr_of().unsized_of().int(Int::U8);
                        }
                    }
                    _ => {
                        tag.int(Int::U64);
                    }
                };
            }
            TyKind::Ref { to, .. } | TyKind::Raw(to) => describe(db, to, tag.addr_of())?,
            TyKind::Slice(elem) => describe(db, elem, tag.unsized_of())?,
            TyKind::Any(_) => name(db, ty, tag)?,
            TyKind::Fn { .. } | TyKind::Type(_) => {
                tag.int(Int::U64);
            }
            TyKind::Enum { backing, .. } => describe(db, backing, tag)?,
            TyKind::Optional(inner) if has_null_niche(db, inner) => describe(db, inner, tag)?,
            TyKind::Optional(inner) => describe(db, inner, tag.union_of(2).struct_of(0))?,
            TyKind::Array(elem, len) => {
                // A length is never negative: `layout` lays out none.
                let len = u64::try_from(constant(db, len)?).map_err(|_| NOT_MONOMORPHIC)?;
                describe(db, elem, tag.array_of(len))?;
            }
            TyKind::Record { union, fields } => {
                if union {
                    tag.union_of(fields.len())
                } else {
                    tag.struct_of(fields.len())
                };
                for &(_, field) in db.types.list(fields) {
                    describe(db, field, tag)?;
                }
            }
            TyKind::Closure { captures, .. } => {
                tag.struct_of(captures.len());
                for &capture in db.types.list(captures) {
                    describe(db, capture, tag)?;
                }
            }
            TyKind::Error(_) => {
                tag.struct_of(0);
            }
            TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) => {
                return Err(NOT_MONOMORPHIC);
            }
        }
        Ok(())
    })
}

/// The ABI integer or float `prim` is laid out as.
fn prim_form(prim: Prim, tag: &mut Tag) {
    match prim {
        Prim::Bool | Prim::U8 => tag.int(Int::U8),
        Prim::Char | Prim::U32 => tag.int(Int::U32),
        Prim::I8 => tag.int(Int::I8),
        Prim::I16 => tag.int(Int::I16),
        Prim::I32 => tag.int(Int::I32),
        Prim::I64 => tag.int(Int::I64),
        Prim::U16 => tag.int(Int::U16),
        Prim::U64 => tag.int(Int::U64),
        Prim::F32 => tag.float(Float::F32),
        Prim::F64 => tag.float(Float::F64),
        Prim::Void | Prim::Never => tag.struct_of(0),
        // `str` is described by its name, so it never passes for its
        // bytes.
        Prim::Str => {
            tag.begin_name();
            tag.put(Prim::Str.name());
            tag.end_name()
        }
        // `module` values exist only at compile time; the type is named
        // like `str`, so it never passes for an integer.
        Prim::Module => {
            tag.begin_name();
            tag.put(Prim::Module.name());
            tag.end_name()
        }
    };
}

/// Writes `ty`'s name as a named type.
fn name(db: &Db, ty: TyId, tag: &mut Tag) -> Emit {
    tag.begin_name();
    text(db, ty, tag)?;
    tag.end_name();
    Ok(())
}

/// `ty`'s text with full paths.
fn text(db: &Db, ty: TyId, out: &mut impl Sink) -> Emit {
    crate::stack::deep(|| {
        match db.types.kind(ty) {
            TyKind::Prim(prim) => out.put(prim.name()),
            TyKind::Ref { mutable, to } => {
                out.put(if mutable { "&mut " } else { "&" });
                text(db, to, out)?;
            }
            TyKind::Raw(to) => {
                out.put("*raw ");
                text(db, to, out)?;
            }
            TyKind::Optional(to) => {
                out.put("?");
                text(db, to, out)?;
            }
            TyKind::Array(elem, len) => {
                out.put("[");
                text(db, elem, out)?;
                let len = constant(db, len)?;
                out.put_fmt(format_args!("; {len}]"));
            }
            TyKind::Slice(elem) => {
                out.put("[");
                text(db, elem, out)?;
                out.put("]");
            }
            TyKind::Fn { params, ret } => {
                out.put("fn");
                list(db, db.types.list(params), out)?;
                out.put(": ");
                text(db, ret, out)?;
            }
            // A closure is its own type, named by the body that holds it, that
            // body's arguments, and its position there, so two closures of
            // one signature are never one type.
            TyKind::Closure { id, args, params, ret, .. } => {
                out.put_fmt(format_args!("closure#{} in ", id.index));
                path(db, id.owner, out);
                arguments(db, db.types.list(args), out)?;
                list(db, db.types.list(params), out)?;
                out.put(": ");
                text(db, ret, out)?;
            }
            TyKind::Named { def, args } => {
                path(db, def, out);
                arguments(db, db.types.list(args), out)?;
            }
            TyKind::Record { union, fields } => {
                out.put(if union { "union { " } else { "struct { " });
                for (index, &(field, ty)) in db.types.list(fields).iter().enumerate() {
                    if index > 0 {
                        out.put(", ");
                    }
                    if let Field::Named(field) = field {
                        out.put_fmt(format_args!("{}: ", db.name(field)));
                    }
                    text(db, ty, out)?;
                }
                out.put(" }");
            }
            TyKind::Enum { backing, variants } => {
                out.put("enum(");
                text(db, backing, out)?;
                out.put(") { ");
                for (index, &(variant, value)) in db.types.list(variants).iter().enumerate() {
                    if index > 0 {
                        out.put(", ");
                    }
                    out.put_fmt(format_args!("{} = {value}", db.name(variant)));
                }
                out.put(" }");
            }
            TyKind::Any(traits) => bounded(db, "any", traits, out)?,
            TyKind::Type(traits) => bounded(db, "type", traits, out)?,
            TyKind::Error(_) => out.put("{error}"),
            TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) => {
                return Err(NOT_MONOMORPHIC);
            }
        }
        Ok(())
    })
}

/// `(a, b)`.
fn list(db: &Db, tys: &[TyId], out: &mut impl Sink) -> Emit {
    out.put("(");
    for (index, &ty) in tys.iter().enumerate() {
        if index > 0 {
            out.put(", ");
        }
        text(db, ty, out)?;
    }
    out.put(")");
    Ok(())
}

/// A named type's arguments, `(a, b)`, or nothing when it has none.
fn arguments(db: &Db, args: &[Arg], out: &mut impl Sink) -> Emit {
    if args.is_empty() {
        return Ok(());
    }
    out.put("(");
    for (index, arg) in args.iter().enumerate() {
        if index > 0 {
            out.put(", ");
        }
        match *arg {
            Arg::Ty(ty) => text(db, ty, out)?,
            Arg::Value(value) => {
                let value = constant(db, value)?;
                out.put_fmt(format_args!("{value}"));
            }
        }
    }
    out.put(")");
    Ok(())
}

/// `any` or `type`, then its bounds, as `any(game::Show, Eq)`.
fn bounded(db: &Db, keyword: &str, traits: List<TraitRefId>, out: &mut impl Sink) -> Emit {
    out.put(keyword);
    if traits.is_empty() {
        return Ok(());
    }
    out.put("(");
    for (index, bound) in db.types.trait_refs(traits).enumerate() {
        if index > 0 {
            out.put(", ");
        }
        path(db, bound.def, out);
        arguments(db, db.types.list(bound.args), out)?;
        for &(item, ty) in db.types.list(bound.assoc) {
            out.put("<");
            path(db, item, out);
            out.put(" = ");
            text(db, ty, out)?;
            out.put(">");
        }
    }
    out.put(")");
    Ok(())
}

/// The full path of `def` (see `sema::display::write_path`), written to a
/// sink, which takes any text.
fn path(db: &Db, def: DefId, out: &mut impl Sink) {
    let _ = crate::sema::display::write_path(db, def, out);
}
