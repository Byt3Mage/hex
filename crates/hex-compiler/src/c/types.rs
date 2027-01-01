//! The types of C that stand for those of the program. A struct has its fields
//! as fields, at the offsets of `types::layout`, which the C compiler checks.
//!
//! | The program's | In C |
//! | --- | --- |
//! | a number, a `bool`, or a `char` | an integer or a float as large |
//! | a reference, a raw pointer, a `*own`, or a function | `P` |
//! | one of those to a slice or a `str` | `S`, with the length |
//! | one of those to an `any(...)` | `O1`, `O2`, ..., with a vtable for each trait |
//! | a union of names alone, or a packed struct | the integer that is stored |
//! | an `Option` with no tag of its own | what its value is |
//! | what takes no memory | nothing: it is left out everywhere |
//! | a vector | a struct of registers, or of lanes (`vectors`) |
//! | anything else | a struct or a union of its own |

use std::{fmt::Write, rc::Rc};

use super::{Failed, Writer};
use crate::{
    eval::info::{self, Form, Info, Tags},
    target::Arch,
    types::{layout::Tag, ty::TyId},
};

/// How a function takes its values, and gives its result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Way {
    /// As C says, where four floats are two halves in two registers.
    C,
    /// As every other function of Hexlang does, for any processor of the target.
    Shared,
    /// As those do that are for the same processors, and only called by each other.
    Apart,
}

/// How the variant of a union is told in C.
#[derive(Clone, Copy, Debug)]
pub enum Told {
    /// The whole value is the tag.
    Whole,
    /// The tag is the field `tag`, beside the payloads.
    Beside,
    /// One value of these bytes of the payload stands for `.none`.
    Unused { offset: u64, bytes: u64, none: u64 },
}

pub fn told(info: &Info) -> Option<Told> {
    match info.layout.as_ref()?.tag.as_ref()? {
        &Tag::Unused { offset, bytes, none } => Some(Told::Unused { offset, bytes, none }),
        &Tag::Stored { bytes, .. } if (bytes == info.size) && (bytes > 0) => Some(Told::Whole),
        Tag::Stored { .. } => Some(Told::Beside),
    }
}

/// The integer type of so many bytes.
pub fn int(signed: bool, bytes: u64) -> &'static str {
    match (signed, bytes) {
        (true, 1) => "i8",
        (true, 2) => "i16",
        (true, 4) => "i32",
        (true, _) => "i64",
        (false, 1) => "u8",
        (false, 2) => "u16",
        (false, 4) => "u32",
        (false, _) => "u64",
    }
}

/// A field on its way into a struct: its name, its type, where it is, and its
/// size and alignment.
struct Member {
    name: String,
    ty: String,
    at: u64,
    size: u64,
    align: u64,
}

impl Writer<'_> {
    pub fn info(&mut self, ty: TyId) -> Result<Rc<Info>, Failed> {
        info::info(self.db, ty).map_err(|_| self.failed(format!("the type `{}`", self.db.show(ty))))
    }

    /// The type of C for `ty`, which takes memory.
    pub fn ty(&mut self, ty: TyId) -> Result<Rc<str>, Failed> {
        let info = self.info(ty)?;
        let width = if self.is_split(&info)? { self.width } else { self.base_width };
        if let Some(known) = self.tys.get(&(ty, width)) {
            return Ok(known.clone());
        }
        let name: Rc<str> = hex_syntax::stack::deep(|| self.new_ty(&info))?.into();
        self.tys.insert((ty, width), name.clone());
        Ok(name)
    }

    /// The same as functions and data have it that are for every processor. It is laid out alike.
    pub fn shared_ty(&mut self, ty: TyId) -> Result<Rc<str>, Failed> {
        let width = std::mem::replace(&mut self.width, self.base_width);
        let name = self.ty(ty);
        self.width = width;
        name
    }

    /// The type of C in which a function takes `ty`, or gives it.
    pub fn passed_ty(&mut self, ty: TyId, way: Way) -> Result<Rc<str>, Failed> {
        let has_registers = matches!(self.db.target().arch, Arch::X86_64 | Arch::Aarch64);
        let info = self.info(ty)?;
        match way {
            Way::C => self.shared_ty(ty),
            _ if has_registers && (info.size == 16) && self.is_floats(&info)? => Ok("F4".into()),
            Way::Shared => self.shared_ty(ty),
            Way::Apart => self.ty(ty),
        }
    }

    /// Whether a struct or an array has nothing in it but `f32`s.
    fn is_floats(&mut self, info: &Info) -> Result<bool, Failed> {
        match &info.form {
            Form::Array { elem, .. } => self.is_float(elem),
            Form::Struct => {
                let mut size = 0;
                for &own in self.db.held(info.ty).iter() {
                    let own = self.info(own)?;
                    if (own.size > 0) && !self.is_float(&own)? {
                        return Ok(false);
                    }
                    size += own.size;
                }
                Ok(size == info.size)
            }
            _ => Ok(false),
        }
    }

    fn is_float(&mut self, info: &Info) -> Result<bool, Failed> {
        Ok(((info.size == 4) && matches!(info.form, Form::Float)) || self.is_floats(info)?)
    }

    /// Whether a value holds a vector that is larger than a register of every processor, where
    /// this function may use larger ones. Then it has a type of C for each.
    fn is_split(&mut self, info: &Info) -> Result<bool, Failed> {
        if self.width == self.base_width {
            return Ok(false);
        }
        if let Some(&known) = self.splits.get(&info.ty) {
            return Ok(known);
        }
        let found = match &info.form {
            Form::Vector { .. } => info.size > self.base_width,
            Form::Array { elem, .. } => self.is_split(elem)?,
            Form::Struct | Form::Union(_) | Form::Raw => {
                let mut found = false;
                for &own in self.db.held(info.ty).iter() {
                    let own = self.info(own)?;
                    found = found || self.is_split(&own)?;
                }
                found
            }
            _ => false,
        };
        self.splits.insert(info.ty, found);
        Ok(found)
    }

    fn new_ty(&mut self, info: &Info) -> Result<String, Failed> {
        if info.size == 0 {
            return Ok("Z".to_string());
        }
        Ok(match &info.form {
            &Form::Int { signed, .. } => int(signed, info.size).to_string(),
            Form::Bool => "u8".to_string(),
            Form::Char => "u32".to_string(),
            Form::Float => {
                let name = if info.size == 4 { "f32" } else { "f64" };
                if !self.db.target().has_float(info.size) {
                    let arch = self.db.target().arch.name();
                    let what = format!(
                        "`{name}` is reached in a program for `{arch}` processors that may have no instructions \
                         for it; `--cpu` names one that has"
                    );
                    return Err(self.wrong(what, None, None));
                }
                name.to_string()
            }
            Form::Thin(_) | Form::Fn => "P".to_string(),
            Form::Wide(_) => "S".to_string(),
            Form::Object { .. } => {
                let count = (info.size / self.db.target().word_bytes()) - 1;
                if self.objects.insert(count) {
                    let _ = writeln!(
                        self.out.types,
                        "typedef struct {{ P p; const W *v[{count}]; }} O{count};"
                    );
                }
                format!("O{count}")
            }
            Form::Packed(_) => int(false, info.size).to_string(),
            Form::Struct => {
                let held = self.db.held(info.ty);
                let mut members = Vec::with_capacity(held.len());
                for (index, &own) in held.iter().enumerate() {
                    let at = info.offset(index as u32);
                    self.member(&mut members, format!("f{index}"), own, at)?;
                }
                members.sort_by_key(|member| member.at);
                let body = fields(&members, info.size, info.align);
                self.declare(info, "struct", &body)
            }
            Form::Array { elem, len } => {
                let own = self.ty(elem.ty)?;
                self.declare(info, "struct", &format!("{own} e[{len}];"))
            }
            Form::Vector { lane, len } => self.vector_ty(info, lane, *len)?,
            Form::Raw => {
                let held = self.db.held(info.ty);
                let mut body = String::new();
                for (index, &own) in held.iter().enumerate() {
                    if self.info(own)?.size > 0 {
                        let own = self.ty(own)?;
                        let _ = write!(body, "{own} f{index}; ");
                    }
                }
                self.declare(info, "union", &body)
            }
            Form::Union(tags) => return self.union(info, tags),
            Form::Slice(_) | Form::Str | Form::Any | Form::Void | Form::Other => {
                return Err(self.failed(format!("a value of the type `{}`", self.db.show(info.ty))));
            }
        })
    }

    fn union(&mut self, info: &Info, tags: &Tags) -> Result<String, Failed> {
        let held = self.db.held(info.ty);
        Ok(match told(info) {
            Some(Told::Whole) => int(tags.signed, info.size).to_string(),
            Some(Told::Unused { .. }) => self.ty(held[tags.some as usize])?.to_string(),
            _ => {
                let tag = info.layout.as_ref().and_then(|layout| layout.tag.as_ref());
                let Some(&Tag::Stored { bytes, .. }) = tag else {
                    return Err(self.failed("a union without a tag".to_string()));
                };
                let mut body = String::new();
                if bytes > 0 {
                    let _ = write!(body, "{} tag; ", int(tags.signed, bytes));
                }
                for (index, &own) in held.iter().enumerate() {
                    let mut members = Vec::new();
                    if bytes > 0 {
                        let ty = int(tags.signed, bytes).to_string();
                        members.push(Member {
                            name: "t".to_string(),
                            ty,
                            at: 0,
                            size: bytes,
                            align: bytes,
                        });
                    }
                    self.member(&mut members, "v".to_string(), own, info.offset(index as u32))?;
                    if members.last().is_some_and(|member| member.name == "v") {
                        let _ = write!(body, "struct {{ {} }} v{index}; ", fields(&members, 0, info.align));
                    }
                }
                self.declare(info, "union", &body)
            }
        })
    }

    /// Adds the field `name` of the type `ty`, if it takes memory.
    fn member(&mut self, members: &mut Vec<Member>, name: String, ty: TyId, at: u64) -> Result<(), Failed> {
        let info = self.info(ty)?;
        if info.size > 0 {
            let ty = self.ty(ty)?.to_string();
            members.push(Member { name, ty, at, size: info.size, align: info.align });
        }
        Ok(())
    }

    /// Writes a type of its own for `info`, a `struct` or a `union`.
    fn declare(&mut self, info: &Info, what: &str, body: &str) -> String {
        let name = format!("T{}", self.tys.len());
        self.declare_as(&name, info, what, body);
        name
    }

    /// The same by the name `name`
    pub(super) fn declare_as(&mut self, name: &str, info: &Info, what: &str, body: &str) {
        let (size, align) = (info.size, info.align);
        let shown = self.db.show(info.ty).replace("*/", "* /");
        let _ = writeln!(
            self.out.types,
            "typedef {what} {{ {body} }} __attribute__((aligned({align}))) {name}; // {}\n\
             static_assert((sizeof({name}) == {size}) && (_Alignof({name}) == {align}), \"{name}\");",
            shown.replace('\n', " "),
        );
    }
}

/// The fields of a struct of `size` bytes. Where C would put one elsewhere, there
/// are bytes before it, or it is packed.
fn fields(members: &[Member], size: u64, align: u64) -> String {
    let mut out = String::new();
    let mut end = 0_u64;
    for (index, member) in members.iter().enumerate() {
        let own = end.next_multiple_of(member.align);
        let is_packed = (member.align > align) || !member.at.is_multiple_of(member.align);
        if (member.at > end) && (is_packed || (own != member.at)) {
            let _ = write!(out, "u8 p{index}[{}]; ", member.at - end);
        }
        let packed = if is_packed { " __attribute__((packed))" } else { "" };
        let _ = write!(out, "{} {}{packed}; ", member.ty, member.name);
        end = member.at + member.size;
    }
    if end.next_multiple_of(align) < size {
        let _ = write!(out, "u8 rest[{}]; ", size - end);
    }
    out
}
