//! `@reify(info)` at compile time: the type a `TypeInfo` describes (spec
//! 7.8.14). The description is read from the argument's bytes and the
//! objects its slices and strings point at, with the layouts of the core
//! reflection types, which `reflect::validate` checked against their
//! declarations.
//!
//! Only types with no declaration are built: anonymous structs, tuples,
//! unions and enums, and every other structural type. The result is
//! interned, so equal descriptions give one type, and the description of
//! such a type builds that type again. What cannot be built is an error
//! naming the part: a named kind, a closure, a description with hidden
//! fields, arguments or attributes, a field or variant named twice, a tuple
//! field not named by its position, a part with no size where a value is
//! held, an enum backing that is not an integer type or a variant value
//! it cannot hold, and a negative array length. An `any(..)` or a
//! `type(..)` is built from the constraint each `TraitInfo` records, so a
//! `TraitInfo` whose name or arguments were changed is refused too.

use super::{
    Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    memory::{Address, word},
    tables::intrinsics::Call,
};
use crate::{
    layout::LayoutKind,
    reflect::{self, tables::variants::PRIMITIVES},
    sema::{
        display,
        items::AdtKind,
        sized::unsized_part,
        traits,
        ty::{Arg, Field, List, Prim, TraitRef, TraitRefId, TyId, TyKind},
        values,
    },
    syntax::symbol::Symbol,
};

type Out = Result<Vec<u8>, ComptimeError>;

/// `@reify(info)`: the type `info` describes, as a `type` value, the
/// index of the type.
pub(super) fn reify(machine: &mut Machine, call: Call) -> Out {
    let info_ty = reflect::type_info_ty(machine.db);
    let bytes = call.args.first().cloned();
    let bytes = machine.verified(bytes)?;
    let ty = machine.described(&bytes, info_ty)?;
    Ok(u64::from(ty.index()).to_le_bytes().to_vec())
}

impl Machine<'_> {
    /// The type the `TypeInfo` value `bytes`, of type `info_ty`, describes.
    fn described(&mut self, bytes: &[u8], info_ty: TyId) -> Result<TyId, ComptimeError> {
        crate::stack::deep(|| {
            let (variant, payload, payload_ty) = self.active(bytes, info_ty)?;
            let kind = match variant.as_str() {
                "primitive" => {
                    let name = self.variant_name(&payload, payload_ty)?;
                    let prim = PRIMITIVES.iter().find(|(_, n)| *n == name).map(|&(prim, _)| prim);
                    TyKind::Prim(self.verified(prim)?)
                }
                "struct_type" => return self.record(&payload, payload_ty, false),
                "union_type" => return self.record(&payload, payload_ty, true),
                "enum_type" => return self.enumeration(&payload, payload_ty),
                "array_type" => {
                    let elem = self.type_part(&payload, payload_ty, "elem")?;
                    let len = self.int_part(&payload, payload_ty, "len")?;
                    if len < 0 {
                        return self.cannot(format!("an array of {len} elements"));
                    }
                    self.held(elem, "an array's element")?;
                    let len = self.db.types.intern_poly(crate::sema::poly::Poly::constant(len));
                    TyKind::Array(elem, len)
                }
                "slice_type" => {
                    let elem = self.type_at(&payload, 0)?;
                    self.held(elem, "a slice's element")?;
                    TyKind::Slice(elem)
                }
                "optional_type" => {
                    let inner = self.type_at(&payload, 0)?;
                    self.held(inner, "an optional's value")?;
                    TyKind::Optional(inner)
                }
                "raw_type" => TyKind::Raw(self.type_at(&payload, 0)?),
                "ref_type" => {
                    let to = self.type_part(&payload, payload_ty, "to")?;
                    let mutable = self.int_part(&payload, payload_ty, "mutable")? != 0;
                    TyKind::Ref { mutable, to }
                }
                "fn_type" => {
                    let mut params = Vec::new();
                    for (elem, _) in self.slice_part(&payload, payload_ty, "params")? {
                        let param = self.type_at(&elem, 0)?;
                        self.held(param, "a function's parameter")?;
                        params.push(param);
                    }
                    let ret = self.type_part(&payload, payload_ty, "ret")?;
                    self.held(ret, "a function's result")?;
                    let params = self.db.types.intern_list(&params);
                    TyKind::Fn { params, ret }
                }
                "any_type" => TyKind::Any(self.constraint(&payload, payload_ty)?),
                "str_type" => TyKind::Prim(Prim::Str),
                "type_type" => TyKind::Type(self.constraint(&payload, payload_ty)?),
                "module_type" => TyKind::Prim(Prim::Module),
                _ => return self.internal(SHAPE),
            };
            Ok(self.db.types.intern(kind))
        })
    }

    /// An anonymous struct, tuple or union from its `StructInfo` or
    /// `UnionInfo`.
    fn record(&mut self, bytes: &[u8], ty: TyId, union: bool) -> Result<TyId, ComptimeError> {
        let what = if union { "union" } else { "struct" };
        let (kind, kind_ty) = self.part(bytes, ty, "kind")?;
        let kind = self.variant_name(&kind, kind_ty)?;
        match kind.as_str() {
            "Named" => return self.cannot(format!("a named {what}; it builds only types with no declaration")),
            "Closure" => return self.cannot("a closure".to_string()),
            _ => {}
        }
        if !self.slice_part(bytes, ty, "args")?.is_empty() {
            return self.cannot(format!(
                "an anonymous {what} with arguments, which only a named type has"
            ));
        }
        if self.int_part(bytes, ty, "hidden")? != 0 {
            return self.cannot(format!("a {what} whose description leaves out fields"));
        }
        if !self.slice_part(bytes, ty, "attrs")?.is_empty() {
            return self.cannot(format!("a {what} with attributes, which only a declaration carries"));
        }
        let tuple = kind == "Tuple";
        let mut fields: Vec<(Field, TyId)> = Vec::new();
        for (index, (elem, elem_ty)) in self.slice_part(bytes, ty, "fields")?.into_iter().enumerate() {
            let name = self.str_part(&elem, elem_ty, "name")?;
            let field_ty = self.type_part(&elem, elem_ty, "ty")?;
            if !self.slice_part(&elem, elem_ty, "attrs")?.is_empty() {
                return self.cannot(format!(
                    "the field `{name}` with attributes, which only a declaration carries"
                ));
            }
            let field = match tuple {
                true if name == index.to_string() => Field::Index(index as u32),
                true => return self.cannot(format!("a tuple whose field `{name}` is not named by its position")),
                false if is_name(&name) => Field::Named(self.db.interner.intern(&name)),
                false => return self.cannot(format!("a {what} with a field named `{name}`, which is not a name")),
            };
            if fields.iter().any(|&(seen, _)| seen == field) {
                return self.cannot(format!("a {what} that lists `{name}` twice"));
            }
            self.held(field_ty, &format!("the field `{name}`"))?;
            fields.push((field, field_ty));
        }
        let fields = self.db.types.intern_list(&fields);
        Ok(self.db.types.intern(TyKind::Record { union, fields }))
    }

    /// An anonymous plain enum from its `EnumInfo`.
    fn enumeration(&mut self, bytes: &[u8], ty: TyId) -> Result<TyId, ComptimeError> {
        let (kind, kind_ty) = self.part(bytes, ty, "kind")?;
        if self.variant_name(&kind, kind_ty)? == "Named" {
            return self.cannot("a named enum; it builds only types with no declaration".to_string());
        }
        if !self.slice_part(bytes, ty, "attrs")?.is_empty() {
            return self.cannot("an enum with attributes, which only a declaration carries".to_string());
        }
        let backing = self.type_part(bytes, ty, "backing")?;
        if !matches!(self.db.types.kind(backing), TyKind::Prim(prim) if prim.is_int()) {
            let shown = display::show(self.db, backing);
            return self.cannot(format!("an enum backed by `{shown}`, which is not an integer type"));
        }
        let class = values::class(self.db, backing);
        let mut variants: Vec<(Symbol, i128)> = Vec::new();
        for (elem, elem_ty) in self.slice_part(bytes, ty, "variants")? {
            let name = self.str_part(&elem, elem_ty, "name")?;
            let value = self.int_part(&elem, elem_ty, "value")?;
            if !self.slice_part(&elem, elem_ty, "attrs")?.is_empty() {
                return self.cannot(format!(
                    "the variant `{name}` with attributes, which only a declaration carries"
                ));
            }
            if !is_name(&name) {
                return self.cannot(format!("an enum with a variant named `{name}`, which is not a name"));
            }
            let symbol = self.db.interner.intern(&name);
            if variants.iter().any(|&(seen, _)| seen == symbol) {
                return self.cannot(format!("an enum that lists `{name}` twice"));
            }
            if variants.iter().any(|&(_, seen)| seen == value) {
                return self.cannot(format!("an enum with two variants of value {value}"));
            }
            if !class.holds(value) {
                let shown = display::show(self.db, backing);
                return self.cannot(format!(
                    "an enum whose variant `{name}` is {value}, which is not a value of `{shown}`"
                ));
            }
            variants.push((symbol, value));
        }
        let variants = self.db.types.intern_list(&variants);
        Ok(self.db.types.intern(TyKind::Enum { backing, variants }))
    }

    /// The traits a `ConstraintInfo` lists, in canonical order. Each
    /// `TraitInfo` came from a description, which records the constraint
    /// `type(K(args))` it describes; one whose name or arguments were
    /// changed no longer describes it, and is refused.
    fn constraint(&mut self, bytes: &[u8], ty: TyId) -> Result<List<TraitRefId>, ComptimeError> {
        let mut traits: Vec<TraitRef> = Vec::new();
        for (elem, elem_ty) in self.slice_part(bytes, ty, "traits")? {
            let of = self.type_part(&elem, elem_ty, "of")?;
            let trait_ref = match self.db.types.kind(of) {
                TyKind::Type(listed) if listed.len() == 1 => self.db.types.trait_ref(self.db.types.at(listed, 0)),
                _ => return self.internal(SHAPE),
            };
            let name = self.str_part(&elem, elem_ty, "name")?;
            let mut path = String::new();
            let _ = display::write_path(self.db, trait_ref.def, &mut path);
            let args = self.slice_part(&elem, elem_ty, "args")?;
            let expected: Vec<Arg> = self.db.types.list(trait_ref.args).to_vec();
            let mut same = (name == path) && (args.len() == expected.len());
            for ((arg, arg_ty), expected) in args.iter().zip(&expected) {
                if !same {
                    break;
                }
                let (variant, payload, _) = self.active(arg, *arg_ty)?;
                same = match (variant.as_str(), expected) {
                    ("ty", Arg::Ty(want)) => self.type_at(&payload, 0)? == *want,
                    ("value", Arg::Value(want)) => {
                        let bits = word(&payload) as i64;
                        self.db.types.poly(*want).as_constant() == Some(i128::from(bits))
                    }
                    _ => false,
                };
            }
            if !same {
                return self.cannot(format!(
                    "the trait `{name}` from a description whose name or arguments were changed; take it from a description of the constraint"
                ));
            }
            traits.push(trait_ref);
        }
        Ok(traits::object_traits(self.db, traits))
    }

    /// Refuses `ty` as `part` of the type built when a value of it cannot
    /// be held: it is, or holds by value, a type with no size.
    fn held(&mut self, ty: TyId, part: &str) -> Result<(), ComptimeError> {
        match unsized_part(self.db, ty) {
            Some(found) => {
                let shown = display::show(self.db, found);
                self.cannot(format!("{part} of type `{shown}`, which has no size"))
            }
            None => Ok(()),
        }
    }

    /// The error for a description `@reify` cannot build.
    fn cannot<T>(&mut self, what: String) -> Result<T, ComptimeError> {
        self.fail(ComptimeErrorKind::Reify { what })
    }

    // ---------------------------------------------------------------------
    // Reading the description

    /// The bytes of the field `name` of the core struct `ty`, cut from
    /// `bytes`, a value of it, and the field's type.
    fn part(&mut self, bytes: &[u8], ty: TyId, name: &str) -> Result<(Vec<u8>, TyId), ComptimeError> {
        let declared = reflect::declared_fields(self.db, ty);
        let layout = self.db.layout(ty);
        let found = declared.iter().position(|(field, _)| field == name).and_then(|index| {
            let LayoutKind::Fields(offsets) = &layout.kind else { return None };
            Some((*offsets.get(index)?, declared[index].1))
        });
        let Some((offset, field_ty)) = found else { return self.internal(SHAPE) };
        let size = self.size(field_ty);
        let part = usize::try_from(offset)
            .ok()
            .and_then(|start| bytes.get(start..start.checked_add(usize::try_from(size).ok()?)?));
        match part {
            Some(part) => Ok((part.to_vec(), field_ty)),
            None => self.internal(SHAPE),
        }
    }

    /// The integer field `name` of the core struct `ty`, sign-extended
    /// from its size.
    fn int_part(&mut self, bytes: &[u8], ty: TyId, name: &str) -> Result<i128, ComptimeError> {
        let (part, _) = self.part(bytes, ty, name)?;
        let bits = word(&part);
        let shift = 64 - (8 * part.len().min(8) as u32);
        Ok(match shift {
            64 => 0,
            _ => i128::from(((bits << shift) as i64) >> shift),
        })
    }

    /// The `type` field `name` of the core struct `ty`.
    fn type_part(&mut self, bytes: &[u8], ty: TyId, name: &str) -> Result<TyId, ComptimeError> {
        let (part, _) = self.part(bytes, ty, name)?;
        self.type_at(&part, 0)
    }

    /// The `type` value at byte `at` of `bytes`: the index of the type it
    /// names (see `comptime::type_value`).
    fn type_at(&mut self, bytes: &[u8], at: usize) -> Result<TyId, ComptimeError> {
        let ty = bytes
            .get(at..at + 8)
            .and_then(|part| u32::try_from(word(part)).ok())
            .and_then(|index| self.db.types.ty_at(index));
        self.verified(ty)
    }

    /// The `&str` field `name` of the core struct `ty`, read from the
    /// object it points into.
    fn str_part(&mut self, bytes: &[u8], ty: TyId, name: &str) -> Result<String, ComptimeError> {
        let (part, _) = self.part(bytes, ty, name)?;
        let (addr, len) = (Address(word(&part[..8])), word(&part[8..]));
        if len == 0 {
            return Ok(String::new());
        }
        let text = self.read(addr, len)?;
        let text = String::from_utf8(text).ok();
        self.verified(text)
    }

    /// The elements of the slice field `name` of the core struct `ty`,
    /// each with the element type.
    fn slice_part(&mut self, bytes: &[u8], ty: TyId, name: &str) -> Result<Vec<(Vec<u8>, TyId)>, ComptimeError> {
        let (part, slice_ty) = self.part(bytes, ty, name)?;
        let elem = match self.db.types.kind(slice_ty) {
            TyKind::Ref { to, .. } => match self.db.types.kind(to) {
                TyKind::Slice(elem) => Some(elem),
                _ => None,
            },
            _ => None,
        };
        let elem = self.verified(elem)?;
        let (start, len) = (Address(word(&part[..8])), word(&part[8..]));
        let stride = self.size(elem);
        let mut out = Vec::new();
        for index in 0..len {
            let at = start.plus(index * stride);
            out.push((self.read(at, stride)?, elem));
        }
        Ok(out)
    }

    /// The name of the variant of the core plain enum `ty` that `bytes`
    /// holds.
    fn variant_name(&mut self, bytes: &[u8], ty: TyId) -> Result<String, ComptimeError> {
        let value = i128::from(word(bytes));
        let name = match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => match &self.db.adt(def).kind {
                AdtKind::Enum { variants, .. } => variants.iter().find(|&&(_, v)| v == value).map(|&(name, _)| name),
                _ => None,
            },
            _ => None,
        };
        let name = self.verified(name)?;
        Ok(self.db.name(name).to_string())
    }

    /// The active variant of the core union `ty` that `bytes` holds: its
    /// name, its payload's bytes, and the payload's type.
    fn active(&mut self, bytes: &[u8], ty: TyId) -> Result<(String, Vec<u8>, TyId), ComptimeError> {
        let layout = self.db.layout(ty);
        let LayoutKind::Union(union) = &layout.kind else { return self.internal(SHAPE) };
        let (tag_at, payload_at) = (union.tag as usize, union.payload as usize);
        let tag = bytes.get(tag_at..tag_at + 4).map(word);
        let tag = self.verified(tag)?;
        let declared = reflect::declared_fields(self.db, ty);
        let Some((name, payload_ty)) = declared.get(tag as usize).cloned() else {
            return self.internal(SHAPE);
        };
        let size = self.size(payload_ty) as usize;
        let payload = bytes.get(payload_at..payload_at + size).map(<[u8]>::to_vec);
        let payload = self.verified(payload)?;
        Ok((name, payload, payload_ty))
    }
}

/// Whether `text` can name a field or variant: a letter or `_`, then
/// letters, digits and `_`.
fn is_name(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(|c| c.is_alphabetic() || c == '_') && chars.all(|c| c.is_alphanumeric() || c == '_')
}

/// A description does not have the shape of its core type, which
/// `reflect::validate` rules out.
const SHAPE: &str = "a description does not have the shape of its core type";
