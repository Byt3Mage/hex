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
    errors::{ComptimeError, ComptimeErrorKind},
    memory::{Address, bytes_of},
    statics::{Static, StaticObject},
};
use crate::{
    comptime::memory::ObjectTy,
    db::Db,
    diagnostics::{Diagnostic, Reported},
    layout::{LayoutKind, Scalar},
    mir::types,
    sema::ty::{Arg, TyId, TyKind},
};

/// Why `items` gave no items.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoItems {
    /// The value is not an iterable a `comptime for` takes.
    NotIterable,
    /// The value has `count` items, more than the caller allows.
    TooMany { count: u128 },
    /// Loading or reading the value met a state the compiler rules out,
    /// kept as an internal error: the proof that it is reported.
    Broken(Reported),
}

/// Where the items of an iterable are, worked out before any is read, so
/// they are counted without being made.
enum Shape {
    /// `count` values of type `elem` that start at `start`, `stride` bytes
    /// apart.
    Elements {
        start: Address,
        count: u64,
        stride: u64,
        elem: TyId,
    },
    /// The integers from `start` up to, not including, `end`, of type
    /// `elem`, `width` bytes wide.
    Range {
        start: i128,
        end: i128,
        elem: TyId,
        width: u64,
    },
}

impl Shape {
    /// How many items there are.
    fn count(&self) -> u128 {
        match *self {
            Shape::Elements { count, .. } => u128::from(count),
            // An empty range, `end` at or before `start`, has none.
            Shape::Range { start, end, .. } => u128::try_from(end.saturating_sub(start)).unwrap_or(0),
        }
    }
}

/// The items of `value`, in order, when there are at most `allowed`; no
/// item is made when there are more, or when `value` is not an iterable a
/// `comptime for` takes.
pub fn items(db: &mut Db, value: &Static, allowed: u64) -> Result<Vec<Static>, NoItems> {
    let mut machine = Machine::new(db);
    let shape = machine.load(value).and_then(|at| machine.shape(at, value.ty));
    let shape = match shape {
        Ok(Some(shape)) => shape,
        Ok(None) => return Err(NoItems::NotIterable),
        Err(error) => return Err(NoItems::Broken(machine.proof(error))),
    };
    let count = shape.count();
    if count > u128::from(allowed) {
        return Err(NoItems::TooMany { count });
    }
    machine
        .each(shape)
        .map_err(|error| NoItems::Broken(machine.proof(error)))
}

impl Machine<'_> {
    /// The proof for `error`, met where only an internal error can be:
    /// splitting a value already computed into its items makes no new
    /// object and runs no code, so only a state the compiler rules out
    /// stops it.
    fn proof(&mut self, error: ComptimeError) -> Reported {
        match error.kind {
            ComptimeErrorKind::Internal { reported, .. } | ComptimeErrorKind::Broken(reported) => reported,
            _ => {
                let at = error.file.map(|file| (file, error.span));
                let what = "splitting a computed value into its items failed";
                self.db.internal_error(Diagnostic::internal(at, what))
            }
        }
    }

    /// Where the items of the iterable of type `ty` at `at` are, or `None`
    /// when it is not one.
    fn shape(&mut self, at: Address, ty: TyId) -> Result<Option<Shape>, ComptimeError> {
        match self.db.types.kind(ty) {
            TyKind::Array(elem, _) => {
                let (start, count, stride) = self.elements(at, ty, 0)?;
                Ok(Some(Shape::Elements { start, count, stride, elem }))
            }
            TyKind::Ref { to, .. } => {
                let target = Address(self.read_word(at, 8)?);
                let len = match self.db.types.kind(to) {
                    TyKind::Slice(_) => self.read_word(at.plus(8), 8)?,
                    TyKind::Array(..) => 0,
                    _ => return Ok(None),
                };
                let Some(elem) = types::element(self.db, to) else { return Ok(None) };
                let (start, count, stride) = self.elements(target, to, len)?;
                Ok(Some(Shape::Elements { start, count, stride, elem }))
            }
            TyKind::Named { def, args } => {
                let inclusive = match self.db.core_name(def) {
                    Some("Range") => false,
                    Some("RangeInclusive") => true,
                    _ => return Ok(None),
                };
                let &[Arg::Ty(elem)] = self.db.types.list(args) else { return Ok(None) };
                self.range(at, ty, elem, inclusive)
            }
            _ => Ok(None),
        }
    }

    /// The items `shape` says where to find, each made static data of its
    /// own.
    fn each(&mut self, shape: Shape) -> Result<Vec<Static>, ComptimeError> {
        match shape {
            Shape::Elements { start, count, stride, elem } => {
                let size = self.size(elem);
                let mut out = Vec::with_capacity(usize::try_from(count).unwrap_or(0));
                for index in 0..count {
                    let bytes = self.read(start.plus(index * stride), size)?;
                    // An item of a computed value holds no `&mut`: the
                    // value itself would not have been computed.
                    match self.extract(&bytes, elem)? {
                        Some(item) => out.push(item),
                        None => return self.internal("an item of a computed value holds a `&mut`"),
                    }
                }
                Ok(out)
            }
            Shape::Range { start, end, elem, width } => Ok((start..end)
                .map(|value| {
                    let object = StaticObject {
                        // Two's complement: a negative item keeps its
                        // low `width` bytes.
                        bytes: bytes_of(value as u64, width).into(),
                        ty: ObjectTy::Value(elem),
                        relocations: Vec::new(),
                    };
                    Static::new(elem, object, Vec::new())
                })
                .collect()),
        }
    }

    /// The range of type `ty` at `at`, of integers of type `elem`: from
    /// its start up to its end, and the end itself when `inclusive`.
    fn range(&mut self, at: Address, ty: TyId, elem: TyId, inclusive: bool) -> Result<Option<Shape>, ComptimeError> {
        let LayoutKind::Scalar(Scalar::Int { bytes, signed }) = self.db.layout(elem).kind.clone() else {
            return Ok(None);
        };
        let LayoutKind::Fields(offsets) = self.db.layout(ty).kind.clone() else { return Ok(None) };
        let (Some(&start_at), Some(&end_at)) = (offsets.first(), offsets.get(1)) else { return Ok(None) };
        let width = u64::from(bytes);
        let read = |machine: &mut Machine, offset: u64| -> Result<i128, ComptimeError> {
            let bits = machine.read_word(at.plus(offset), width)?;
            Ok(match signed {
                true => i128::from(sign_extend(bits, width)),
                false => i128::from(bits),
            })
        };
        let (start, end) = (read(self, start_at)?, read(self, end_at)?);
        // An item is at most `u64::MAX`, so one past it fits.
        let end = if inclusive { end + 1 } else { end };
        Ok(Some(Shape::Range { start, end, elem, width }))
    }
}
