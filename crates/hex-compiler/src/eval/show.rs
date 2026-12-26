//! A computed value as text, for tests and for looking into problems.

use super::{
    Base, DataId, Pointer, Stop, Undefined,
    info::{Form, Info},
    ops::Float,
    run::Machine,
    values::{Given, Meta, widen},
};
use crate::{
    db::Db,
    types::ty::{Field, TyId, TyKind},
};

impl Db {
    /// The value of the type `ty` that `id` is, with what its references refer
    /// to.
    pub fn show_data(&mut self, id: DataId, ty: TyId) -> String {
        let mut machine = Machine::new(self);
        let pointer = Pointer::to(Base::Data(id));
        let shown = match machine.info(ty) {
            Ok(info) => machine.show(pointer, &info, 0),
            Err(stop) => Err(stop),
        };
        shown.unwrap_or_else(|stop| format!("<{stop:?}>"))
    }
}

/// How many references are followed.
const DEEPEST: usize = 16;

impl Machine<'_> {
    fn show(&mut self, pointer: Pointer, info: &Info, depth: usize) -> Result<String, Stop> {
        let list = |parts: Vec<String>| parts.join(", ");
        Ok(match &info.form {
            Form::Void => "{}".to_string(),
            Form::Struct | Form::Packed(_) => {
                let held = self.db.held(info.ty);
                let mut parts = Vec::with_capacity(held.len());
                for (index, &ty) in held.iter().enumerate() {
                    let own = self.info(ty)?;
                    let at = pointer.plus(info.offset(index as u32));
                    let shown = match &info.form {
                        Form::Packed(bits) => {
                            let whole = self.read_number(pointer, info.size, info.align)?;
                            let signed = matches!(own.form, Form::Int { signed: true, .. });
                            widen(whole >> bits[index].from, bits[index].width, signed).to_string()
                        }
                        _ => self.show(at, &own, depth)?,
                    };
                    parts.push(match self.name_of_part(info.ty, index) {
                        Some(name) => format!("{name}: {shown}"),
                        None => shown,
                    });
                }
                format!("{{{}}}", list(parts))
            }
            Form::Union(_) => {
                let (tag, Some(variant)) = self.tag_at(pointer, info)? else {
                    return Err(Undefined::NoValue.into());
                };
                let _ = tag;
                let own = self.db.held(info.ty)[variant as usize];
                let name = self
                    .name_of_part(info.ty, variant as usize)
                    .unwrap_or(variant.to_string());
                match self.db.types.kind(own) {
                    TyKind::Void => format!(".{name}"),
                    _ => {
                        let own = self.info(own)?;
                        let payload = self.show(pointer.plus(info.offset(variant)), &own, depth)?;
                        format!(".{name}({payload})")
                    }
                }
            }
            Form::Array { elem, len } => self.show_all(pointer, elem, *len, depth)?,
            Form::Raw => "<raw>".to_string(),
            _ if info.size == 0 => "<nothing>".to_string(),
            _ => match self.load(pointer, info)? {
                Given::One(value) => self.show_word(value, info, depth)?,
                Given::Two(to, Meta::Len(len)) => {
                    let (Form::Wide(ty), true) = (&info.form, depth < DEEPEST) else {
                        return Ok("...".to_string());
                    };
                    match &self.info(*ty)?.form {
                        Form::Slice(elem) => format!("&{}", self.show_all(to, elem, len, depth + 1)?),
                        _ if len == 0 => "\"\"".to_string(),
                        _ => {
                            let (at, from) = self.reach(to, len, 1)?;
                            let bytes = &self.block(at).bytes[from..(from + (len as usize))];
                            format!("{:?}", String::from_utf8_lossy(bytes))
                        }
                    }
                }
                Given::Two(to, Meta::Object(ty)) => {
                    let own = self.info(ty)?;
                    let name = self.db.show(ty);
                    format!("&{name} {}", self.show(to, &own, depth + 1)?)
                }
                _ => "<other>".to_string(),
            },
        })
    }

    fn show_word(&mut self, value: Pointer, info: &Info, depth: usize) -> Result<String, Stop> {
        Ok(match info.form {
            Form::Int { signed, bits } => widen(value.at, bits, signed).to_string(),
            Form::Bool => (value.at != 0).to_string(),
            Form::Char => format!("{:?}", char::from_u32(value.at as u32).unwrap_or_default()),
            Form::Float => match Float::of(value.at, info.size) {
                Float::F32(x) => format!("{x:?}"),
                Float::F64(x) => format!("{x:?}"),
            },
            Form::Thin(to) if matches!(self.db.types.kind(info.ty), TyKind::Ref { .. }) && (depth < DEEPEST) => {
                let to = self.info(to)?;
                format!("&{}", self.show(value, &to, depth + 1)?)
            }
            Form::Fn => match value.base {
                Some(Base::Fn(code)) => self.db.show_code(self.db.code(code)),
                _ => "<fn>".to_string(),
            },
            _ => "<pointer>".to_string(),
        })
    }

    fn show_all(&mut self, pointer: Pointer, elem: &Info, len: u64, depth: usize) -> Result<String, Stop> {
        let mut parts = Vec::new();
        for index in 0..len {
            parts.push(self.show(pointer.plus(index * elem.size), elem, depth)?);
        }
        Ok(format!("[{}]", parts.join(", ")))
    }

    fn name_of_part(&mut self, ty: TyId, index: usize) -> Option<String> {
        let name = match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => self.db.fields(def).fields[index].name,
            TyKind::Record { fields, .. } => self.db.types.list(fields)[index].0,
            _ => return None,
        };
        match name {
            Field::Named(name) => Some(self.db.text(name).to_string()),
            Field::Index(_) => None,
        }
    }
}
