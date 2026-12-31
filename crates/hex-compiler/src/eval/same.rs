//! Whether two values are the same, which arguments that are known at compile time are
//! compared by (spec 7.6.5): by what they hold, and through references by what those
//! refer to.
//!
//! A value is written out as a list of words, its key, that another has as well only
//! when it is the same value. One datum is kept for each key, and stands for all.

use hex_syntax::span::Span;

use super::{
    DataId, Pointer, Run, Stop, To,
    info::{Form, Info},
    ops::Float,
    run::Machine,
    values::{Given, Meta},
};
use crate::{
    bodies::tree::FnRef,
    db::Db,
    made::Known,
    types::{
        kinds,
        ty::{TyId, TyKind},
    },
};

/// How many references are followed. One that is deeper is compared by where it points.
const DEEPEST: usize = 64;

impl Db {
    /// The datum that stands for all values that are the same as `data`, of the type `ty`.
    /// `None` when it has none, which is reported.
    pub(crate) fn same_data(&mut self, data: DataId, ty: TyId) -> Option<DataId> {
        let mut key = vec![ty.to_bits()];
        let mut machine = Machine::new(self);
        let info = machine.info(ty).ok()?;
        match machine.key(Pointer::to(To::Data(data)), &info, 0, &mut key) {
            Ok(()) => {
                let key: Box<[u64]> = key.into();
                if let Some(&known) = self.eval.same.get(&key) {
                    return Some(known);
                }
                self.eval.same.insert(key, data);
            }
            Err(Stop::Failed) => return None,
            // It refers to bytes without a value, so it is the same as no other.
            Err(Stop::Why(_)) => {}
        }
        self.eval.arguments.insert(data, ty);
        Some(data)
    }

    /// The data of a reference to `bytes`, which is of the type `ty`.
    pub(crate) fn slice_data(&mut self, bytes: &[u8], ty: TyId) -> DataId {
        let data = self.eval.memory.new_slice(bytes);
        self.eval.arguments.insert(data, ty);
        data
    }

    /// A constant that holds `data`, which `same_data` or `slice_data` gave.
    pub(crate) fn constant_of(&mut self, data: DataId) -> FnRef {
        if let Some(&known) = self.made.holding.get(&data) {
            return known;
        }
        let ty = self.eval.arguments[&data];
        let root = self.package_items(Db::CORE).root;
        let of = self.make_known(root, Span::default(), ty, Known::Data(data));
        self.made.holding.insert(data, of);
        of
    }

    /// `data`, which `same_data` gave, as messages name it: a text or a number as it is
    /// written, and anything else by its type.
    pub(crate) fn name_of_data(&self, data: DataId) -> String {
        let ty = self.eval.arguments[&data];
        let own = self.data(data);
        match self.types.kind(ty) {
            TyKind::Ref { to, .. } if self.types.kind(to) == TyKind::Str => {
                let word = self.eval.memory.word();
                let len = own.number(word, word).unwrap_or(0) as usize;
                let text = match own.pointer(0).map(|pointer| (pointer.base.to(), pointer.at as usize)) {
                    Some((To::Data(text), from)) => {
                        String::from_utf8_lossy(&self.data(text).bytes()[from..(from + len)]).into_owned()
                    }
                    _ => String::new(),
                };
                format!("{text:?}")
            }
            TyKind::Module => self.canonical_path(self.module_at(data.into())),
            TyKind::Float { bits } => {
                let bytes = u64::from(bits / 8) as usize;
                match Float::of(own.number(0, bytes).unwrap_or(0), bytes as u64) {
                    Float::F32(x) => format!("{x:?}"),
                    Float::F64(x) => format!("{x:?}"),
                }
            }
            _ => format!("<{}>", self.show(ty)),
        }
    }
}

impl Machine<'_> {
    /// Adds what is at `pointer`, a value of the type of `info`, to `key`.
    fn key(&mut self, pointer: Pointer, info: &Info, depth: usize, key: &mut Vec<u64>) -> Run<()> {
        match &info.form {
            _ if info.size == 0 => {}
            Form::Struct => {
                let held = self.db.held(info.ty);
                for (index, &ty) in held.iter().enumerate() {
                    let own = self.info(ty)?;
                    self.key(pointer.plus(info.offset(index as u32)), &own, depth, key)?;
                }
            }
            Form::Packed(_) => key.push(self.read_number(pointer, info.size, info.align)?),
            Form::Union(_) => {
                let (tag, variant) = self.tag_at(pointer, info)?;
                key.push(tag);
                if let Some(variant) = variant {
                    let own = self.db.held(info.ty)[variant as usize];
                    if self.db.types.kind(own) != TyKind::Void {
                        let own = self.info(own)?;
                        self.key(pointer.plus(info.offset(variant)), &own, depth, key)?;
                    }
                }
            }
            Form::Array { elem, len } | Form::Vector { lane: elem, len } => {
                self.key_of_all(pointer, elem, *len, depth, key)?
            }
            // Nothing tells what the bytes are, so each is one of its own.
            Form::Raw => key.extend([pointer.base.bits(), pointer.at]),
            _ => match self.load(pointer, info)? {
                Given::One(to) => self.key_behind(to, Meta::None, info, depth, key)?,
                Given::Two(to, meta) => self.key_behind(to, meta, info, depth, key)?,
                Given::Nothing => {}
                Given::Memory { pointer, .. } => key.extend([pointer.base.bits(), pointer.at]),
            },
        }
        Ok(())
    }

    fn key_of_all(&mut self, first: Pointer, elem: &Info, len: u64, depth: usize, key: &mut Vec<u64>) -> Run<()> {
        for index in 0..len {
            self.key(first.plus(index * elem.size), elem, depth, key)?;
        }
        Ok(())
    }

    /// Adds a number or a pointer that was read. What a reference refers to is added in
    /// its place, but not what may change, which is another for each that there is.
    fn key_behind(&mut self, to: Pointer, meta: Meta, info: &Info, depth: usize, key: &mut Vec<u64>) -> Run<()> {
        let behind = match (self.db.types.kind(info.ty), meta) {
            (TyKind::Ref { mutable: false, .. }, Meta::Object(ty)) => Some(ty),
            (TyKind::Ref { mutable: false, to, .. }, _) => Some(to),
            _ => None,
        };
        let is_kept = matches!(to.base.to(), To::Data(_) | To::Nothing);
        let behind = behind.filter(|&ty| is_kept && (depth < DEEPEST) && !kinds::holds_cell(self.db, None, ty));
        let Some(ty) = behind else {
            if let Meta::Len(len) = meta {
                key.push(len);
            }
            key.extend([to.base.bits(), to.at]);
            return Ok(());
        };
        let own = self.info(ty)?;
        match (&own.form, meta) {
            (Form::Slice(elem), Meta::Len(len)) => {
                key.push(len);
                self.key_of_all(to, elem, len, depth + 1, key)
            }
            (_, Meta::Len(len)) => {
                key.push(len);
                if len > 0 {
                    let at = self.reach(to, len, 1)?;
                    let bytes = self.db.eval.memory.bytes(at)?;
                    key.extend(bytes.chunks(8).map(|bytes| {
                        let mut word = [0; 8];
                        word[..bytes.len()].copy_from_slice(bytes);
                        u64::from_le_bytes(word)
                    }));
                }
                Ok(())
            }
            _ => {
                if let Meta::Object(ty) = meta {
                    key.push(ty.to_bits());
                }
                self.key(to, &own, depth + 1, key)
            }
        }
    }
}
