//! The items a `comptime for` visits: a value computed at compile time,
//! split into one value per item. The iterable is an array, a reference to
//! an array or a slice, or a `Range` or `RangeInclusive` of an integer
//! type; anything else has no items here, and the checker reports it
//! before asking.
//!
//! Each item is read out of the iterable as it lies in memory and made
//! static data of its own, so items that hold the same thing are the same
//! value however they were reached.

use super::{
    Machine,
    arith::sign_extend,
    memory::{Address, bytes_of, word},
    statics::{Static, StaticObject},
};
use crate::{
    comptime::memory::ObjectTy,
    db::Db,
    layout::{LayoutKind, Scalar},
    mir::types,
    sema::ty::{Arg, TyId, TyKind},
};

/// The items of `value`, in order, or `None` when it is not an iterable a
/// `comptime for` takes.
pub fn items(db: &mut Db, value: &Static) -> Option<Vec<Static>> {
    let mut machine = Machine::new(db);
    let at = machine.load(value);
    machine.items(at, value.ty)
}

impl Machine<'_> {
    /// The items of the iterable of type `ty` at `at`.
    fn items(&mut self, at: Address, ty: TyId) -> Option<Vec<Static>> {
        match self.db.types.kind(ty) {
            TyKind::Array(elem, _) => {
                let (start, count, stride) = self.elements(at, ty, 0);
                self.each(start, count, stride, elem)
            }
            TyKind::Ref { to, .. } => {
                let target = Address(self.memory.read_word(at, 8));
                let len = match self.db.types.kind(to) {
                    TyKind::Slice(_) => self.memory.read_word(at.plus(8), 8),
                    TyKind::Array(..) => 0,
                    _ => return None,
                };
                let elem = types::element(self.db, to)?;
                let (start, count, stride) = self.elements(target, to, len);
                self.each(start, count, stride, elem)
            }
            TyKind::Named { def, args } => {
                let inclusive = match self.db.core_name(def) {
                    Some("Range") => false,
                    Some("RangeInclusive") => true,
                    _ => return None,
                };
                let &[Arg::Ty(elem)] = self.db.types.list(args) else { return None };
                self.range(at, ty, elem, inclusive)
            }
            _ => None,
        }
    }

    /// The `count` values of type `elem` that start at `start`, `stride`
    /// bytes apart.
    fn each(&mut self, start: Address, count: u64, stride: u64, elem: TyId) -> Option<Vec<Static>> {
        let size = self.size(elem);
        let mut out = Vec::with_capacity(count as usize);
        for index in 0..count {
            let bytes = self.memory.read(start.plus(index * stride), size).to_vec();
            out.push(self.extract(&bytes, elem)?);
        }
        Some(out)
    }

    /// The integers of the range of type `ty` at `at`: from `start` up to
    /// `end`, and `end` itself when `inclusive`.
    fn range(&mut self, at: Address, ty: TyId, elem: TyId, inclusive: bool) -> Option<Vec<Static>> {
        let LayoutKind::Scalar(Scalar::Int { bytes, signed }) = self.db.layout(elem).kind.clone() else {
            return None;
        };
        let LayoutKind::Fields(offsets) = self.db.layout(ty).kind.clone() else { return None };
        let width = u64::from(bytes);
        let read = |machine: &mut Machine, offset: u64| -> i128 {
            let bits = word(machine.memory.read(at.plus(offset), width));
            match signed {
                true => i128::from(sign_extend(bits, width)),
                false => i128::from(bits),
            }
        };
        let (start, end) = (read(self, offsets[0]), read(self, offsets[1]));
        let end = if inclusive { end + 1 } else { end };
        let items = (start..end)
            .map(|value| Static {
                ty: elem,
                objects: vec![StaticObject {
                    bytes: bytes_of(value as u64, width).into(),
                    ty: ObjectTy::Value(elem),
                    relocations: Vec::new(),
                }],
            })
            .collect();
        Some(items)
    }
}
