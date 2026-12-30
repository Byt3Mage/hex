//! Pointers of compile-time code, and the numbers of what they point at.

use crate::{
    resolve::DefId,
    types::ty::{TraitRefId, TyId},
};

/// A value computed at compile time that is kept in the program, in `Db::data`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DataId(pub u32);

/// A function that a pointer points at, in `Eval::codes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CodeId(pub u32);

/// A vtable that a pointer points at, in `Eval::vtables`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VtableId(pub u32);

/// The table of the methods of the trait `of`, for the type `ty`. That of an
/// `any` that lists no trait has none.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Vtable {
    pub ty: TyId,
    pub of: Option<TraitRefId>,
}

/// What a pointer points into.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum To {
    /// The pointer is a number.
    Nothing,
    /// A local, by its number among all that there are.
    Stack(u32),
    Heap(u32),

    // What stays when the evaluation ends.
    Data(DataId),
    Static(DefId),
    Fn(CodeId),
    /// A function or a variable of an `extern` block.
    Foreign(DefId),
    Vtable(VtableId),
}

/// The block that a pointer may be used for: its provenance (spec 10.21.9). It
/// is `To` in one word: the top three bits are the kind, and the low 32 the
/// number. A number of the stack or the heap is given to one block after
/// another, so the 29 bits between count those that ended.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Base(u64);

const KIND_AT: u32 = 61;
const USE: u64 = 1 << 32;
const LAST_USE: u64 = (1 << (KIND_AT - 32)) - 1;

impl Base {
    pub const NONE: Base = Base(0);

    #[inline]
    pub fn to(self) -> To {
        let number = self.0 as u32;
        match self.0 >> KIND_AT {
            0 => To::Nothing,
            1 => To::Stack(number),
            2 => To::Heap(number),
            3 => To::Data(DataId(number)),
            4 => To::Static(DefId::new(number as usize)),
            5 => To::Fn(CodeId(number)),
            6 => To::Foreign(DefId::new(number as usize)),
            _ => To::Vtable(VtableId(number)),
        }
    }

    pub fn is_none(self) -> bool {
        self == Base::NONE
    }

    /// That of the next block with the number. `None` when there were so many
    /// that they cannot be told apart.
    pub fn next(self) -> Option<Base> {
        let uses = (self.0 >> 32) & LAST_USE;
        (uses < LAST_USE).then_some(Base(self.0 + USE))
    }

    /// That of the last block with the number.
    #[cfg(test)]
    pub fn last(self) -> Base {
        Base(self.0 | (LAST_USE * USE))
    }

    /// Another word for each base.
    pub fn bits(self) -> u64 {
        self.0
    }

    /// The base that `bits` gave.
    pub fn from_bits(bits: u64) -> Base {
        Base(bits)
    }
}

/// For the stack and the heap, the first block with the number.
impl From<To> for Base {
    fn from(to: To) -> Base {
        let (kind, number) = match to {
            To::Nothing => return Base::NONE,
            To::Stack(number) => (1, number),
            To::Heap(number) => (2, number),
            To::Data(id) => (3, id.0),
            To::Static(def) => (4, def.index() as u32),
            To::Fn(id) => (5, id.0),
            To::Foreign(def) => (6, def.index() as u32),
            To::Vtable(id) => (7, id.0),
        };
        Base((kind << KIND_AT) | u64::from(number))
    }
}

// A pointer is copied for every value that is read.
const _: () = assert!(size_of::<Pointer>() == 16);

/// An address: that of byte `at` of its block. Without a block it is the
/// number `at`, which points at nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Pointer {
    pub base: Base,
    pub at: u64,
}

impl Pointer {
    pub fn to(to: To) -> Pointer {
        Pointer { base: to.into(), at: 0 }
    }

    pub fn number(at: u64) -> Pointer {
        Pointer { base: Base::NONE, at }
    }

    pub fn plus(self, by: u64) -> Pointer {
        Pointer { at: self.at.wrapping_add(by), ..self }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_base_is_what_it_was_made_of() {
        let all = [
            To::Nothing,
            To::Stack(0),
            To::Stack(u32::MAX),
            To::Heap(7),
            To::Data(DataId(u32::MAX)),
            To::Static(DefId::new(5)),
            To::Fn(CodeId(0)),
            To::Foreign(DefId::new(5)),
            To::Vtable(VtableId(9)),
        ];
        for (index, &to) in all.iter().enumerate() {
            assert_eq!(Base::from(to).to(), to);
            assert!(!all[..index].iter().any(|&other| Base::from(other) == Base::from(to)));
        }
    }

    #[test]
    fn a_number_is_given_out_until_its_uses_run_out() {
        let first = Base::from(To::Heap(3));
        let second = first.next().expect("there are more");
        assert_ne!(first, second);
        assert_eq!(second.to(), To::Heap(3));
        assert_eq!(first.last().to(), To::Heap(3));
        assert_eq!(first.last().next(), None);
    }
}
