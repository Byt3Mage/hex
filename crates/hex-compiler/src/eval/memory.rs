//! The memory of the abstract machine (spec 10.21.8): blocks of bytes, each of
//! which has a value or none, and pointers that know the block they came from.
//!
//! A pointer in memory is eight bytes that hold its offset in its block, and
//! beside them, in `links`, the block. So a pointer is never a number while
//! compiling, and its bytes one at a time have no value.
//!
//! What is in static data stays when the evaluation ends, so it points at
//! nothing but static data, functions, and vtables.

use std::collections::BTreeMap;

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

/// The block that a pointer may be used for: its provenance (spec 10.21.9).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Base {
    /// A local, by its number among all that there are, and how many times
    /// that number was given to one before.
    Local {
        slot: u32,
        uses: u32,
    },
    Heap(u32),

    // What stays when the evaluation ends.
    Data(DataId),
    Static(DefId),
    Fn(CodeId),
    /// A function or a variable of an `extern` block.
    Foreign(DefId),
    Vtable(VtableId),
}

// A pointer is copied for every value that is read.
const _: () = assert!(size_of::<Pointer>() == 24);

/// An address: that of byte `at` of its block. Without a block it is the
/// number `at`, which points at nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Pointer {
    pub base: Option<Base>,
    pub at: u64,
}

impl Pointer {
    pub fn to(base: Base) -> Pointer {
        Pointer { base: Some(base), at: 0 }
    }

    pub fn number(at: u64) -> Pointer {
        Pointer { base: None, at }
    }

    pub fn plus(self, by: u64) -> Pointer {
        Pointer { at: self.at.wrapping_add(by), ..self }
    }
}

/// The size of a pointer.
pub const WORD: usize = 8;

/// Bytes of memory. Those without a value are 0 in `known`, and all others 1.
#[derive(Clone, Debug, Default)]
pub struct Block {
    pub bytes: Vec<u8>,
    pub known: Vec<u8>,
    /// The block of each pointer that is stored, by its offset.
    pub links: BTreeMap<usize, Base>,
    pub align: u64,
}

/// What a read of some bytes finds wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unreadable {
    /// Some have no value.
    Unknown,
    /// Some are of a pointer, and a number was asked for.
    Pointer,
}

impl Block {
    pub fn new(size: usize, align: u64) -> Block {
        let mut block = Block::default();
        block.reset(size, align);
        block
    }

    /// Makes it a block of `size` bytes that have no value.
    pub fn reset(&mut self, size: usize, align: u64) {
        self.bytes.clear();
        self.bytes.resize(size, 0);
        self.known.clear();
        self.known.resize(size, 0);
        self.links.clear();
        self.align = align;
    }

    /// The offsets of the pointers that have a byte in `at..(at + size)`.
    fn linked(&self, at: usize, size: usize) -> impl Iterator<Item = (usize, Base)> + '_ {
        let first = at.saturating_sub(WORD - 1);
        self.links.range(first..(at + size)).map(|(&at, &base)| (at, base))
    }

    /// Takes the values of `at..(at + size)` away. A pointer that is partly in
    /// it loses all of its bytes.
    pub fn forget(&mut self, at: usize, size: usize) {
        self.unlink(at, size);
        self.known[at..(at + size)].fill(0);
    }

    fn unlink(&mut self, at: usize, size: usize) {
        if self.links.is_empty() || (size == 0) {
            return;
        }
        let gone: Vec<usize> = self.linked(at, size).map(|(at, _)| at).collect();
        for link in gone {
            self.links.remove(&link);
            self.known[link..(link + WORD)].fill(0);
        }
    }

    pub fn write(&mut self, at: usize, bytes: &[u8]) {
        if !self.links.is_empty() {
            self.unlink(at, bytes.len());
        }
        self.bytes[at..(at + bytes.len())].copy_from_slice(bytes);
        self.known[at..(at + bytes.len())].fill(1);
    }

    /// Writes the lowest `size` bytes of `number`.
    pub fn write_number(&mut self, at: usize, size: usize, number: u64) {
        self.write(at, &number.to_le_bytes()[..size]);
    }

    pub fn write_pointer(&mut self, at: usize, pointer: Pointer) {
        self.write_number(at, WORD, pointer.at);
        if let Some(base) = pointer.base {
            self.links.insert(at, base);
        }
    }

    #[inline]
    pub fn is_known(&self, at: usize, size: usize) -> bool {
        let known = &self.known[at..(at + size)];
        match known.try_into() {
            Ok(word) => u64::from_le_bytes(word) == 0x0101_0101_0101_0101,
            Err(_) => known.iter().all(|&known| known != 0),
        }
    }

    /// The number in the `size` bytes at `at`, at most eight.
    pub fn number(&self, at: usize, size: usize) -> Result<u64, Unreadable> {
        if !self.is_known(at, size) {
            return Err(Unreadable::Unknown);
        }
        if !self.links.is_empty() && self.linked(at, size).next().is_some() {
            return Err(Unreadable::Pointer);
        }
        let mut word = [0; WORD];
        word[..size].copy_from_slice(&self.bytes[at..(at + size)]);
        Ok(u64::from_le_bytes(word))
    }

    pub fn pointer(&self, at: usize) -> Result<Pointer, Unreadable> {
        if let Some(&base) = self.links.get(&at) {
            let mut word = [0; WORD];
            word.copy_from_slice(&self.bytes[at..(at + WORD)]);
            return Ok(Pointer { base: Some(base), at: u64::from_le_bytes(word) });
        }
        self.number(at, WORD).map(Pointer::number)
    }

    /// Copies `size` bytes from `from` on in `source`, as they are: those without
    /// a value have none here either. What is there of a pointer that is not
    /// copied whole has none.
    pub fn copy(&mut self, at: usize, source: &Block, from: usize, size: usize) {
        self.unlink(at, size);
        self.bytes[at..(at + size)].copy_from_slice(&source.bytes[from..(from + size)]);
        self.known[at..(at + size)].copy_from_slice(&source.known[from..(from + size)]);
        if !source.links.is_empty() && (size > 0) {
            for (link, base) in source.linked(from, size) {
                self.link_copy((link, base), from, at, size);
            }
        }
    }

    /// `copy` within the block, where the two ranges may overlap.
    pub fn copy_within(&mut self, at: usize, from: usize, size: usize) {
        if (at == from) || (size == 0) {
            return;
        }
        let links: Vec<(usize, Base)> = match self.links.is_empty() {
            true => Vec::new(),
            false => self.linked(from, size).collect(),
        };
        let known = match links.is_empty() {
            true => Vec::new(),
            // What `unlink` takes away may be a part of what is copied.
            false => self.known[from..(from + size)].to_vec(),
        };
        self.bytes.copy_within(from..(from + size), at);
        if links.is_empty() {
            self.known.copy_within(from..(from + size), at);
            // What is written over is no pointer any more, and the bytes left of
            // one that is cut have no value.
            if !self.links.is_empty() {
                let copied = self.known[at..(at + size)].to_vec();
                self.unlink(at, size);
                self.known[at..(at + size)].copy_from_slice(&copied);
            }
            return;
        }
        self.unlink(at, size);
        self.known[at..(at + size)].copy_from_slice(&known);
        for link in links {
            self.link_copy(link, from, at, size);
        }
    }

    /// Puts the pointer at `link`, copied from `from` to `at`, where it goes.
    fn link_copy(&mut self, (link, base): (usize, Base), from: usize, at: usize, size: usize) {
        let is_whole = (link >= from) && ((link + WORD) <= (from + size));
        if is_whole {
            self.links.insert((link - from) + at, base);
            return;
        }
        let start = link.max(from);
        let end = (link + WORD).min(from + size);
        self.known[((start - from) + at)..((end - from) + at)].fill(0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pointer(slot: u32, at: u64) -> Pointer {
        Pointer { base: Some(Base::Heap(slot)), at }
    }

    #[test]
    fn a_pointer_is_copied_whole_or_not_at_all() {
        let mut block = Block::new(32, 8);
        block.write_pointer(0, pointer(3, 5));
        block.write_number(8, 8, 7);
        assert_eq!(block.number(0, 8), Err(Unreadable::Pointer));
        assert_eq!(block.number(4, 1), Err(Unreadable::Pointer));

        let mut other = Block::new(32, 8);
        other.copy(16, &block, 0, 16);
        assert_eq!(other.pointer(16), Ok(pointer(3, 5)));
        assert_eq!(other.number(24, 8), Ok(7));
        other.copy(0, &block, 4, 8);
        assert_eq!(other.number(0, 4), Err(Unreadable::Unknown));
        assert_eq!(other.number(4, 4), Ok(7));

        block.write_number(7, 1, 1);
        assert_eq!(block.pointer(0), Err(Unreadable::Unknown));
        assert_eq!(block.number(7, 1), Ok(1));
    }

    #[test]
    fn ranges_that_overlap_are_copied_as_one() {
        let mut block = Block::new(40, 8);
        for index in 0..4 {
            block.write_pointer(index * 8, pointer(index as u32, 0));
        }
        block.copy_within(8, 0, 32);
        for index in 0..4 {
            assert_eq!(block.pointer((index * 8) + 8), Ok(pointer(index as u32, 0)));
        }
        block.copy_within(0, 8, 32);
        assert_eq!(block.pointer(0), Ok(pointer(0, 0)));
        assert_eq!(block.pointer(24), Ok(pointer(3, 0)));
        // A number over the middle of two pointers.
        block.write_number(32, 8, 9);
        block.copy_within(4, 32, 8);
        assert_eq!(block.number(4, 8), Ok(9));
        assert_eq!(block.number(0, 4), Err(Unreadable::Unknown));
        assert_eq!(block.number(12, 4), Err(Unreadable::Unknown));
    }
}
