//! Bytes of memory that know what they hold (spec 10.21.8).
//!
//! Beside each byte is a mark: whether it has no value, has one, or is part of
//! a pointer. A pointer is a word, four or eight bytes as on the target, that holds
//! its offset in its block, and the block is beside it. So a pointer is never a number
//! while compiling, and its bytes one at a time have no value that can be read.
//!
//! Nearly all pointers are at a multiple of their size, so `bases` has one place for
//! each word. Those that `write_unaligned` puts elsewhere are in `odd`.

use std::{collections::BTreeMap, ops::Range};

use super::pointer::{Base, Pointer};

/// The most bytes that a number has. There are always whole multiples of it, whatever the
/// size of a word.
pub const NUMBER: usize = 8;

/// The size of a pointer. It is a power of two, so nothing has to be divided.
#[derive(Clone, Copy, Debug)]
struct Word {
    shift: u32,
}

impl Word {
    fn of(bytes: usize) -> Word {
        Word { shift: bytes.trailing_zeros() }
    }

    #[inline(always)]
    fn bytes(self) -> usize {
        1 << self.shift
    }

    /// Whether a word starts at `at`.
    #[inline(always)]
    fn starts_at(self, at: usize) -> bool {
        (at & (self.bytes() - 1)) == 0
    }

    /// Which word the byte `at` is in.
    #[inline(always)]
    fn index(self, at: usize) -> usize {
        at >> self.shift
    }

    /// Where the word starts that the byte `at` is in.
    #[inline(always)]
    fn start(self, at: usize) -> usize {
        self.index(at) << self.shift
    }
}

// The marks.
const NONE: u8 = 0;
const VALUE: u8 = 1;
/// Part of a pointer that is at a multiple of its size.
const POINTER: u8 = 2;
/// Part of a pointer that is in `odd`.
const ODD: u8 = 3;

/// The bit that both kinds of pointers have, in the marks of eight bytes.
const ANY_POINTER: u64 = u64::from_le_bytes([POINTER & ODD; NUMBER]);
const ALL_VALUES: u64 = u64::from_le_bytes([VALUE; NUMBER]);

/// What a read of some bytes finds wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unreadable {
    /// Some have no value.
    Unknown,
    /// Some are of a pointer, and a number was asked for.
    Pointer,
}

/// There are always whole multiples of `NUMBER` of them.
#[derive(Debug)]
pub struct Bytes {
    word: Word,
    bytes: Vec<u8>,
    marks: Vec<u8>,
    /// The block of the pointer in each word, when the marks there say that it is
    /// one.
    bases: Vec<Base>,
    /// The block of each other pointer, by where it starts.
    odd: BTreeMap<usize, Base>,
}

impl Bytes {
    /// None yet, for pointers of `size` bytes
    pub fn for_pointers(size: usize) -> Bytes {
        Bytes {
            word: Word::of(size),
            bytes: Vec::new(),
            marks: Vec::new(),
            bases: Vec::new(),
            odd: BTreeMap::new(),
        }
    }

    /// The size of a pointer
    #[inline(always)]
    pub fn word(&self) -> usize {
        self.word.bytes()
    }

    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Makes room for all bytes before `end`. New ones are 0, and have no value.
    pub fn reserve(&mut self, end: usize) {
        if end > self.bytes.len() {
            let len = end.next_multiple_of(NUMBER);
            self.bytes.resize(len, 0);
            self.marks.resize(len, NONE);
            self.bases.resize(self.word.index(len), Base::NONE);
        }
    }

    /// Drops what is from `end` on. The room for `room` bytes of it is kept.
    pub fn truncate(&mut self, end: usize, room: usize) {
        if !self.odd.is_empty() {
            self.odd.split_off(&end);
        }
        let len = (end + room).next_multiple_of(NUMBER);
        if self.bytes.len() > len {
            self.bytes.truncate(len);
            self.bytes.shrink_to_fit();
            self.marks.truncate(len);
            self.marks.shrink_to_fit();
            self.bases.truncate(self.word.index(len));
            self.bases.shrink_to_fit();
        }
    }

    /// Takes the values of a whole block away, which starts at `at`, a multiple of `NUMBER`.
    pub fn clear(&mut self, at: usize, size: usize) {
        let end = (at + size).next_multiple_of(NUMBER);
        self.marks[at..end].fill(NONE);
        if !self.odd.is_empty() {
            self.odd.retain(|start, _| !(at..end).contains(start));
        }
    }

    pub fn bytes(&self, range: Range<usize>) -> &[u8] {
        &self.bytes[range]
    }

    /// Makes those of the bytes 0 that have no value.
    pub fn blank(&mut self, range: Range<usize>) {
        for at in range {
            if self.marks[at] == NONE {
                self.bytes[at] = 0;
            }
        }
    }

    // ---------------------------------------------------------------------
    // Pointers

    /// Whether a pointer starts at `at`.
    fn starts(&self, at: usize) -> bool {
        match self.marks[at] {
            POINTER => self.word.starts_at(at),
            ODD => self.odd.contains_key(&at),
            _ => false,
        }
    }

    /// The pointers that start in the range, in order.
    pub fn pointers(&self, range: Range<usize>) -> impl Iterator<Item = usize> + '_ {
        let parts = (range.start / NUMBER)..range.end.div_ceil(NUMBER);
        parts
            .filter(|part| (low(&self.marks, part * NUMBER, NUMBER) & ANY_POINTER) != 0)
            .flat_map(|part| (part * NUMBER)..((part + 1) * NUMBER))
            .filter(move |&at| range.contains(&at) && self.starts(at))
    }

    /// Changes the block of the pointer that starts at `at`.
    pub fn set_base(&mut self, at: usize, base: Base) {
        match self.word.starts_at(at) {
            true => self.bases[self.word.index(at)] = base,
            false => {
                self.odd.insert(at, base);
            }
        }
    }

    fn base(&self, at: usize) -> Base {
        match self.word.starts_at(at) {
            true => self.bases[self.word.index(at)],
            false => self.odd.get(&at).copied().unwrap_or(Base::NONE),
        }
    }

    /// Whether every pointer that has a byte in the range is one of `bases`, and
    /// all in it.
    #[inline]
    fn is_plain(&self, at: usize, size: usize) -> bool {
        let end = at + size;
        self.odd.is_empty()
            && (self.word.starts_at(at) || (self.marks[at] != POINTER))
            && (self.word.starts_at(end) || (self.marks[end - 1] != POINTER))
    }

    /// Where the pointers start that have a byte in the range, which is not empty.
    /// Without `all`, those of `bases` that are all in it are left out.
    fn touched(&self, at: usize, size: usize, all: bool) -> Vec<usize> {
        let end = at + size;
        let mut found = Vec::new();
        let before = match self.marks[at] {
            POINTER => Some(self.word.start(at)),
            ODD => self.odd.range(..=at).next_back().map(|(&start, _)| start),
            _ => None,
        };
        found.extend(before.filter(|&start| start < at));
        if all {
            found.extend(self.pointers(at..end));
            return found;
        }
        found.extend(self.odd.range(at..end).map(|(&start, _)| start));
        let last = self.word.start(end);
        if (last >= at) && (last < end) && (self.marks[last] == POINTER) {
            found.push(last);
        }
        found
    }

    /// Takes the values of the pointers away that have a byte in the range, but
    /// for those of `bases` that are all in it, which what is written there next
    /// replaces.
    #[inline]
    fn cut(&mut self, at: usize, size: usize) {
        if (size > 0) && !self.is_plain(at, size) {
            for start in self.touched(at, size, false) {
                self.marks[start..(start + self.word.bytes())].fill(NONE);
                self.odd.remove(&start);
            }
        }
    }

    // ---------------------------------------------------------------------
    // Reads

    /// Whether all of the bytes have a value, and none is of a pointer.
    pub fn check(&self, at: usize, size: usize) -> Result<(), Unreadable> {
        let marks = &self.marks[at..(at + size)];
        if marks.iter().all(|&mark| mark == VALUE) {
            return Ok(());
        }
        match marks.contains(&NONE) {
            true => Err(Unreadable::Unknown),
            false => Err(Unreadable::Pointer),
        }
    }

    /// The number in the `size` bytes at `at`, at most eight.
    #[inline]
    pub fn number(&self, at: usize, size: usize) -> Result<u64, Unreadable> {
        let marks = low(&self.marks, at, size);
        if marks != ALL_VALUES.unbounded_shr(((NUMBER - size) * 8) as u32) {
            self.check(at, size)?;
        }
        Ok(low(&self.bytes, at, size))
    }

    pub fn pointer(&self, at: usize) -> Result<Pointer, Unreadable> {
        if self.starts(at) {
            let offset = low(&self.bytes, at, self.word());
            return Ok(Pointer { base: self.base(at), at: offset });
        }
        self.number(at, self.word()).map(Pointer::number)
    }

    // ---------------------------------------------------------------------
    // Writes

    /// Takes the values of the bytes away. A pointer that is partly in the range
    /// loses all of its bytes.
    pub fn forget(&mut self, at: usize, size: usize) {
        self.cut(at, size);
        self.marks[at..(at + size)].fill(NONE);
    }

    /// Writes the lowest `size` bytes of `number`, at most eight.
    #[inline]
    pub fn set_number(&mut self, at: usize, size: usize, number: u64) {
        self.cut(at, size);
        set_low(&mut self.bytes, at, size, number);
        set_low(&mut self.marks, at, size, ALL_VALUES);
    }

    pub fn set_pointer(&mut self, at: usize, pointer: Pointer) {
        self.set_number(at, self.word(), pointer.at);
        if !pointer.base.is_none() {
            self.link(at, pointer.base);
        }
    }

    pub fn write(&mut self, at: usize, bytes: &[u8]) {
        self.cut(at, bytes.len());
        self.bytes[at..(at + bytes.len())].copy_from_slice(bytes);
        self.marks[at..(at + bytes.len())].fill(VALUE);
    }

    pub fn set_zero(&mut self, at: usize, size: usize) {
        self.cut(at, size);
        self.bytes[at..(at + size)].fill(0);
        self.marks[at..(at + size)].fill(VALUE);
    }

    /// Makes the word at `at` a pointer into `base`.
    fn link(&mut self, at: usize, base: Base) {
        let mark = if self.word.starts_at(at) { POINTER } else { ODD };
        self.marks[at..(at + self.word.bytes())].fill(mark);
        self.set_base(at, base);
    }

    /// Copies `size` bytes from `from` on, as they are: those without a value have
    /// none afterwards either, and neither have those of a pointer that is not
    /// copied whole. The two ranges may overlap.
    pub fn copy(&mut self, to: usize, from: usize, size: usize) {
        if to != from {
            self.copy_of(to, None, from, size);
        }
    }

    /// `copy` from other bytes.
    pub fn copy_from(&mut self, to: usize, other: &Bytes, from: usize, size: usize) {
        self.copy_of(to, Some(other), from, size);
    }

    fn copy_of(&mut self, to: usize, other: Option<&Bytes>, from: usize, size: usize) {
        if size == 0 {
            return;
        }
        let end = from + size;
        // Whole pointers of `bases` are copied with their word when they are at the
        // same place in it. All others are put in one by one.
        let word = self.word;
        let same = word.starts_at(to ^ from);
        let source = other.unwrap_or(self);
        let mut apart = Vec::new();
        if !same || !source.is_plain(from, size) {
            let starts = source.touched(from, size, !same);
            apart.extend(starts.into_iter().map(|start| (start, source.base(start))));
        }
        let gone = match self.is_plain(to, size) {
            true => Vec::new(),
            false => self.touched(to, size, false),
        };
        let (first, last) = (word.index(from + word.bytes() - 1), word.index(end));
        let words = if same && (first < last) { first..last } else { 0..0 };
        let to_word = word.index(to + word.bytes() - 1);
        match other {
            Some(other) => {
                self.bytes[to..(to + size)].copy_from_slice(&other.bytes[from..end]);
                self.marks[to..(to + size)].copy_from_slice(&other.marks[from..end]);
                if !words.is_empty() {
                    self.bases[to_word..(to_word + words.len())].copy_from_slice(&other.bases[words]);
                }
            }
            None => {
                self.bytes.copy_within(from..end, to);
                self.marks.copy_within(from..end, to);
                if !words.is_empty() {
                    self.bases.copy_within(words, to_word);
                }
            }
        }
        // What is left of a pointer that was partly written over
        for start in gone {
            self.odd.remove(&start);
            if start < to {
                self.marks[start..to].fill(NONE);
            }
            if (start + word.bytes()) > (to + size) {
                self.marks[(to + size)..(start + word.bytes())].fill(NONE);
            }
        }
        for (start, base) in apart {
            if (start >= from) && ((start + word.bytes()) <= end) {
                self.link((start - from) + to, base);
                continue;
            }
            let (first, last) = (start.max(from), (start + word.bytes()).min(end));
            self.marks[((first - from) + to)..((last - from) + to)].fill(NONE);
        }
    }
}

/// The `size` bytes at `at` as a number. Each size that a number usually has is
/// one read.
#[inline(always)]
fn low(bytes: &[u8], at: usize, size: usize) -> u64 {
    let bytes = &bytes[at..(at + size)];
    match *bytes {
        [a] => a.into(),
        [a, b] => u16::from_le_bytes([a, b]).into(),
        [a, b, c, d] => u32::from_le_bytes([a, b, c, d]).into(),
        [a, b, c, d, e, f, g, h] => u64::from_le_bytes([a, b, c, d, e, f, g, h]),
        _ => {
            let mut word = [0; NUMBER];
            word[..size].copy_from_slice(bytes);
            u64::from_le_bytes(word)
        }
    }
}

#[inline(always)]
fn set_low(bytes: &mut [u8], at: usize, size: usize, number: u64) {
    let bytes = &mut bytes[at..(at + size)];
    match size {
        1 => bytes[0] = number as u8,
        2 => bytes.copy_from_slice(&(number as u16).to_le_bytes()),
        4 => bytes.copy_from_slice(&(number as u32).to_le_bytes()),
        8 => bytes.copy_from_slice(&number.to_le_bytes()),
        _ => bytes.copy_from_slice(&number.to_le_bytes()[..size]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::pointer::To;

    /// What one byte holds.
    #[derive(Clone, Copy, PartialEq)]
    enum Cell {
        Nothing,
        Value(u8),
        /// The byte `at` of the pointer that was written `id`th.
        Part {
            id: usize,
            at: usize,
        },
    }

    /// The same as `Bytes`, with nothing done to make it fast.
    struct Model {
        word: usize,
        cells: Vec<Cell>,
        pointers: Vec<Pointer>,
    }

    impl Model {
        fn whole(&self, at: usize) -> Option<Pointer> {
            let Cell::Part { id, at: 0 } = *self.cells.get(at)? else { return None };
            let is_whole =
                (0..self.word).all(|index| self.cells.get(at + index) == Some(&Cell::Part { id, at: index }));
            is_whole.then(|| self.pointers[id])
        }

        fn write(&mut self, at: usize, cells: &[Cell]) {
            self.cells[at..(at + cells.len())].copy_from_slice(cells);
            // What is not a whole pointer any more has no value.
            for index in 0..self.cells.len() {
                if let Cell::Part { at, .. } = self.cells[index]
                    && index.checked_sub(at).and_then(|start| self.whole(start)).is_none()
                {
                    self.cells[index] = Cell::Nothing;
                }
            }
        }

        fn set_number(&mut self, at: usize, size: usize, number: u64) {
            let cells: Vec<Cell> = number.to_le_bytes()[..size]
                .iter()
                .map(|&byte| Cell::Value(byte))
                .collect();
            self.write(at, &cells);
        }

        fn set_pointer(&mut self, at: usize, pointer: Pointer) {
            let id = self.pointers.len();
            self.pointers.push(pointer);
            let cells: Vec<Cell> = (0..self.word).map(|at| Cell::Part { id, at }).collect();
            self.write(at, &cells);
        }

        /// Copies as if each pointer were written anew, so that two copies are told apart.
        fn copy(&mut self, to: usize, from: usize, size: usize) {
            let mut cells = self.cells[from..(from + size)].to_vec();
            for index in 0..size {
                if let Some(pointer) = self.whole(from + index)
                    && ((index + self.word) <= size)
                {
                    let id = self.pointers.len();
                    self.pointers.push(pointer);
                    for (at, cell) in cells[index..(index + self.word)].iter_mut().enumerate() {
                        *cell = Cell::Part { id, at };
                    }
                }
            }
            for (index, cell) in cells.iter_mut().enumerate() {
                if let Cell::Part { at, .. } = *cell
                    && ((index < at) || ((index - at + self.word) > size))
                {
                    *cell = Cell::Nothing;
                }
            }
            self.write(to, &cells);
        }

        fn number(&self, at: usize, size: usize) -> Result<u64, Unreadable> {
            let cells = &self.cells[at..(at + size)];
            if cells.contains(&Cell::Nothing) {
                return Err(Unreadable::Unknown);
            }
            cells.iter().rev().try_fold(0, |number, cell| match cell {
                &Cell::Value(byte) => Ok((number << 8) | u64::from(byte)),
                _ => Err(Unreadable::Pointer),
            })
        }

        fn pointer(&self, at: usize) -> Result<Pointer, Unreadable> {
            match self.whole(at) {
                Some(pointer) => Ok(pointer),
                None => self.number(at, self.word).map(Pointer::number),
            }
        }
    }

    /// Numbers that look random, and are the same each time
    struct Random(u64);

    impl Random {
        fn below(&mut self, end: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % (end as u64)) as usize
        }
    }

    fn assert_same(bytes: &Bytes, model: &Model) {
        let len = model.cells.len();
        for size in [1, 2, 3, 4, 8] {
            for at in 0..=(len - size) {
                assert_eq!(bytes.number(at, size), model.number(at, size));
            }
        }
        for at in 0..=(len - model.word) {
            assert_eq!(bytes.pointer(at), model.pointer(at));
        }
        let starts: Vec<usize> = (0..len).filter(|&at| model.whole(at).is_some()).collect();
        assert_eq!(bytes.pointers(0..len).collect::<Vec<_>>(), starts);
    }

    #[test]
    fn it_does_what_the_model_does() {
        does_what_the_model_does(4);
        does_what_the_model_does(8);
    }

    fn does_what_the_model_does(word: usize) {
        const LEN: usize = 48;
        for seed in 1..=300_u64 {
            let mut random = Random(0x9e37_79b9_7f4a_7c15 ^ seed);
            let mut bytes = Bytes::for_pointers(word);
            bytes.reserve(LEN);
            let mut model = Model {
                word,
                cells: vec![Cell::Nothing; LEN],
                pointers: Vec::new(),
            };
            // Half of them have no pointer at an odd place, as nearly all programs.
            let step = if (seed % 2) == 0 { word } else { 1 };
            for _ in 0..40 {
                let size = [1, 2, 4, 8, 3, 8, 24, 13][random.below(8)];
                let at = random.below(LEN - size + 1);
                match random.below(6) {
                    0 | 1 => {
                        let to = To::Heap(random.below(4) as u32);
                        let pointer = Pointer::to(to).plus(random.below(100) as u64);
                        let at = (random.below(LEN - word + 1) / step) * step;
                        bytes.set_pointer(at, pointer);
                        model.set_pointer(at, pointer);
                    }
                    2 => {
                        let (number, size) = (random.below(usize::MAX) as u64, size.min(NUMBER));
                        bytes.set_number(at, size, number);
                        model.set_number(at, size, number);
                    }
                    3 => {
                        bytes.forget(at, size);
                        model.write(at, &vec![Cell::Nothing; size]);
                    }
                    _ => {
                        let mut from = random.below(LEN - size + 1);
                        if step == word {
                            from = ((from / word) * word) + (at % word);
                            from = if (from + size) > LEN { at } else { from };
                        }
                        if random.below(2) == 0 {
                            let mut other = Bytes::for_pointers(word);
                            other.reserve(LEN);
                            other.copy_from(0, &bytes, 0, LEN);
                            bytes.copy_from(at, &other, from, size);
                            model.copy(at, from, size);
                        } else {
                            bytes.copy(at, from, size);
                            if at != from {
                                model.copy(at, from, size);
                            }
                        }
                    }
                }
                assert_same(&bytes, &model);
            }
            assert!((step == 1) || bytes.odd.is_empty());
        }
    }
}
