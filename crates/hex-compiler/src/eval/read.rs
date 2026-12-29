//! What the compiler reads of a value that was computed: the condition of a `comptime
//! if`, the items of a `comptime for`, a type, or a `Field`.

use super::{
    Base, Block, Data, DataId, Pointer,
    info::{Form, info},
    memory::WORD,
    run::Machine,
    values::widen,
};
use crate::{
    db::Db,
    resolve::DefId,
    types::{
        ty::{Field, TyId, TyKind},
        values,
    },
};

/// Where in static data a value is. What has no bytes may be in none.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Spot {
    data: Option<DataId>,
    at: usize,
}

impl From<DataId> for Spot {
    fn from(data: DataId) -> Spot {
        Spot { data: Some(data), at: 0 }
    }
}

impl Spot {
    pub fn plus(self, by: u64) -> Spot {
        Spot { at: self.at + (by as usize), ..self }
    }
}

impl Db {
    fn number_at(&self, spot: Spot, size: usize) -> u64 {
        let block = spot.data.map(|data| &self.data(data).block);
        block.and_then(|block| block.number(spot.at, size).ok()).unwrap_or(0)
    }

    /// What the pointer at `spot` points at, and the word after the pointer, which is
    /// the length for a slice or a `str`.
    pub(crate) fn behind(&mut self, spot: Spot) -> (Spot, u64) {
        let pointer = spot.data.and_then(|data| self.data(data).block.pointer(spot.at).ok());
        let data = match pointer.and_then(|pointer| pointer.base) {
            Some(Base::Data(id)) => Some(id),
            Some(Base::Static(def)) => self.const_data(def),
            _ => None,
        };
        let at = pointer.map_or(0, |pointer| pointer.at as usize);
        let has_more = spot
            .data
            .is_some_and(|data| self.data(data).block.bytes.len() >= (spot.at + (2 * WORD)));
        let len = if has_more { self.number_at(spot.plus(WORD as u64), WORD) } else { 0 };
        (Spot { data, at }, len)
    }

    /// The text at `spot`, a `&str`.
    pub(crate) fn text_at(&mut self, spot: Spot) -> String {
        let (Spot { data: Some(data), at }, len) = self.behind(spot) else { return String::new() };
        let bytes = &self.data(data).block.bytes[at..];
        String::from_utf8_lossy(&bytes[..(len as usize)]).into_owned()
    }

    /// The `u32` at `spot`.
    pub(crate) fn word_at(&self, spot: Spot) -> u32 {
        self.number_at(spot, 4) as u32
    }

    /// The type at `spot`, a `type`.
    pub(crate) fn type_at(&self, spot: Spot) -> TyId {
        TyId::from_bits(self.number_at(spot, WORD))
    }

    /// The module at `spot`, a `module`.
    pub(crate) fn module_at(&self, spot: Spot) -> DefId {
        DefId::new(self.number_at(spot, WORD) as usize)
    }

    /// The value at `spot`, of the type `ty`, when it is one that types can hold.
    pub(crate) fn known_at(&mut self, spot: Spot, ty: TyId) -> Option<i128> {
        values::kind_of(self, ty)?;
        let own = info(self, ty).ok()?;
        let number = self.number_at(spot, own.size as usize);
        self.known_of(number, ty, None)
    }

    /// The value that a field of a packed struct has, whose `width` bits are `bits`.
    pub(crate) fn known_of_bits(&mut self, bits: u64, width: u32, ty: TyId) -> Option<i128> {
        self.known_of(bits, ty, Some(width))
    }

    /// The value of the type `ty` that is stored as `number`, or in only `width` bits.
    fn known_of(&mut self, number: u64, ty: TyId, width: Option<u32>) -> Option<i128> {
        values::kind_of(self, ty)?;
        let own = info(self, ty).ok()?;
        Some(match &own.form {
            &Form::Int { signed, bits } => widen(number, width.unwrap_or(bits), signed),
            Form::Union(tags) => {
                let same = |value: u64| match width {
                    Some(width) if width < 64 => ((value ^ number) << (64 - width)) == 0,
                    _ => value == number,
                };
                let variant = tags.values.iter().position(|&value| same(value));
                values::tags(self, ty)?.get(variant?)?.value
            }
            _ => number.into(),
        })
    }

    /// All bits of the value at `spot`, of the type `ty`, a packed struct.
    pub(crate) fn bits_at(&mut self, spot: Spot, ty: TyId) -> u64 {
        let size = self.layout(ty).map_or(0, |layout| layout.size);
        self.number_at(spot, size as usize)
    }

    /// The bits of an `f64` that is the float at `spot`, of the type `ty`.
    pub(crate) fn float_at(&mut self, spot: Spot, ty: TyId) -> u64 {
        match self.types.kind(ty) {
            TyKind::Float { bits: 32 } => f64::from(f32::from_bits(self.number_at(spot, 4) as u32)).to_bits(),
            _ => self.number_at(spot, 8),
        }
    }

    /// The variant of the union at `spot`, of the type `ty`, with its payload and the type
    /// of that. `None` for a value of an open union that is none.
    pub(crate) fn variant_at(&mut self, spot: Spot, ty: TyId) -> Option<(u32, Spot, TyId)> {
        let own = info(self, ty).ok()?;
        let base = spot.data.map(Base::Data);
        let (_, variant) = Machine::new(self)
            .tag_at(Pointer { base, at: spot.at as u64 }, &own)
            .ok()?;
        let variant = variant?;
        let part = self.held(ty)[variant as usize];
        Some((variant, spot.plus(own.offset(variant)), part))
    }

    /// The field `name` of the struct at `spot`, of the type `ty`, with its type.
    pub(crate) fn part_at(&mut self, spot: Spot, ty: TyId, name: Field) -> Option<(Spot, TyId)> {
        let (index, part) = crate::types::kinds::field_of(self, None, ty, name)?;
        let offset = self.layout(ty).ok()?.offset_of(Some(index));
        Some((spot.plus(offset), part))
    }

    /// Static data that holds what is at `spot`, a value of the type `ty`.
    pub(crate) fn data_at(&mut self, spot: Spot, ty: TyId) -> Option<DataId> {
        let layout = self.layout(ty).ok()?;
        let size = layout.size as usize;
        let mut block = Block::new(size, layout.align);
        if let (Some(data), true) = (spot.data, size > 0) {
            block.copy(0, &self.data(data).clone().block, spot.at, size);
        }
        Some(self.new_data(Some(Data { block, changes: false })))
    }
}
