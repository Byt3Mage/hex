//! The memory of the abstract machine (spec 10.21.8): the stack, the heap, and
//! static data, each one long row of bytes.
//!
//! A block is a part of one of them, and a pointer knows the block it came from.
//! `reach` checks a pointer, and only what it gives can be read or written. A call
//! also uses its own memory through `own`, which needs no check: that is a part of
//! the stack, and has a block only where a pointer is to it.
//!
//! There is one memory for all evaluations. One may start another, whose blocks
//! come after those of the first and are gone when it ends. What is in static data
//! stays, so it points at nothing but static data, functions, and vtables.

use std::ops::Range;

use hex_syntax::fx::HashMap;

use super::{
    Run, Stop, Undefined, Why,
    bytes::{Bytes, NUMBER, Unreadable},
    pointer::{Base, DataId, Pointer, To},
};

/// How much memory is kept for the next evaluation.
const ROOM: usize = 1 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Space {
    Stack,
    Heap,
    Data,
}

/// Memory that a pointer was found to reach
#[derive(Clone, Copy, Debug)]
pub struct At {
    space: Space,
    at: usize,
    size: usize,
}

/// Memory that may be written too
#[derive(Clone, Copy, Debug)]
pub struct AtMut(At);

impl At {
    /// The `size` bytes from the one at `offset` on.
    #[inline]
    pub fn part(self, offset: usize, size: usize) -> At {
        assert!((offset + size) <= self.size, "a part is in what it is of");
        At { at: self.at + offset, size, ..self }
    }

    pub fn overlaps(self, other: At) -> bool {
        (self.space == other.space) && (self.at < (other.at + other.size)) && (other.at < (self.at + self.size))
    }
}

impl AtMut {
    #[inline]
    pub fn part(self, offset: usize, size: usize) -> AtMut {
        AtMut(self.0.part(offset, size))
    }

    /// The same, for a read
    #[inline]
    pub fn read(self) -> At {
        self.0
    }
}

#[derive(Clone, Copy, Debug)]
struct Block {
    space: Space,
    /// What a pointer into it has. That of one that ended is another, or none.
    base: Base,
    start: usize,
    size: usize,
    align: u64,
    kept: Option<Kept>,
}

impl Block {
    /// The `size` bytes from the one at `at` on, as a pointer to them finds them.
    #[inline]
    fn part(&self, at: u64, size: u64, align: u64) -> Run<At> {
        debug_assert!(align.is_power_of_two());
        let len = self.size as u64;
        let is_in = (at <= len) && (size <= (len - at));
        if is_in && (align <= self.align) && ((at & (align - 1)) == 0) {
            return Ok(At {
                space: self.space,
                at: self.start + (at as usize),
                size: size as usize,
            });
        }
        Err(self.wrong(at, size, align))
    }

    /// Why `part` has nothing to give.
    #[cold]
    fn wrong(&self, at: u64, size: u64, align: u64) -> Stop {
        let len = self.size as u64;
        match (at <= len) && (size <= (len - at)) {
            true => Undefined::Misaligned(align).into(),
            false => Undefined::OutOfBlock { start: at, end: at.wrapping_add(size), size: len }.into(),
        }
    }
}

/// Why there is no block for `base`.
#[cold]
fn no_block(base: Base) -> Stop {
    let why = match base.to() {
        To::Stack(_) => Undefined::EndedLocal,
        To::Heap(_) => Undefined::Freed,
        To::Nothing => Undefined::Dangling,
        To::Data(_) | To::Static(_) | To::Fn(_) | To::Foreign(_) | To::Vtable(_) => Undefined::NoData,
    };
    why.into()
}

/// That a block becomes static data, or is, so nothing writes to it.
#[derive(Clone, Copy, Debug)]
struct Kept {
    /// It has an `UnsafeCell`, so the program may write to it.
    changes: bool,
    /// The static data, once there is some.
    data: Option<DataId>,
}

/// Where the stack ends
#[derive(Clone, Copy, Debug)]
pub struct Top {
    blocks: usize,
    end: usize,
}

impl Top {
    pub fn end(self) -> usize {
        self.end
    }
}

/// What there was before an evaluation
pub struct Before {
    top: Top,
    floor: usize,
    heap: usize,
    heap_end: usize,
    free: HashMap<usize, Vec<u32>>,
    limit: usize,
    taken: usize,
}

pub struct Memory {
    spaces: [Bytes; 3],
    /// All blocks that the stack had at once. Only the first `used` are live. The
    /// others are kept for the base of the next block there.
    stack: Vec<Block>,
    used: usize,
    stack_end: usize,
    /// Where the stack of the evaluation starts
    floor: usize,
    heap: Vec<Block>,
    heap_end: usize,
    /// The blocks of the heap that ended, by how many bytes there is room for.
    free: HashMap<usize, Vec<u32>>,
    /// All static data, by its `DataId`.
    data: Vec<Block>,
    /// How many bytes the evaluation may use at once.
    limit: usize,
    /// How many it uses of the heap.
    taken: usize,
}

impl Memory {
    /// Nothing yet, for pointers of `size` bytes
    pub fn for_pointers(size: usize) -> Memory {
        Memory {
            spaces: [(); 3].map(|()| Bytes::for_pointers(size)),
            stack: Vec::new(),
            used: 0,
            stack_end: 0,
            floor: 0,
            heap: Vec::new(),
            heap_end: 0,
            free: HashMap::default(),
            data: Vec::new(),
            limit: 0,
            taken: 0,
        }
    }

    /// The size of a pointer
    #[inline(always)]
    pub fn word(&self) -> usize {
        self.spaces[0].word()
    }

    // ---------------------------------------------------------------------
    // Evaluations

    /// Starts an evaluation that may use `limit` bytes at once.
    pub fn begin(&mut self, limit: usize) -> Before {
        Before {
            top: self.top(),
            floor: std::mem::replace(&mut self.floor, self.stack_end),
            heap: self.heap.len(),
            heap_end: self.heap_end,
            free: std::mem::take(&mut self.free),
            limit: std::mem::replace(&mut self.limit, limit),
            taken: std::mem::replace(&mut self.taken, 0),
        }
    }

    /// Ends the evaluation that `begin` started, with all of its blocks.
    pub fn finish(&mut self, before: Before) {
        self.used = before.top.blocks;
        self.stack_end = before.top.end;
        self.floor = before.floor;
        self.heap.truncate(before.heap);
        self.heap_end = before.heap_end;
        self.free = before.free;
        self.limit = before.limit;
        self.taken = before.taken;
        self.space_mut(Space::Stack).truncate(before.top.end, ROOM);
        self.space_mut(Space::Heap).truncate(before.heap_end, ROOM);
    }

    fn space(&self, space: Space) -> &Bytes {
        &self.spaces[space as usize]
    }

    fn space_mut(&mut self, space: Space) -> &mut Bytes {
        &mut self.spaces[space as usize]
    }

    /// Whether the evaluation may use so many bytes more.
    fn has_room(&self, bytes: usize) -> bool {
        let used = self.taken + (self.stack_end - self.floor);
        bytes <= self.limit.saturating_sub(used)
    }

    // ---------------------------------------------------------------------
    // The stack

    pub fn top(&self) -> Top {
        Top { blocks: self.used, end: self.stack_end }
    }

    /// Adds a block that has no value yet.
    pub fn push(&mut self, size: u64, align: u64) -> Run<Pointer> {
        let size = usize::try_from(size).unwrap_or(usize::MAX);
        let start = self.stack_end;
        self.enter(start, [size.min(isize::MAX as usize).next_multiple_of(NUMBER), 0], 0..0)?;
        Ok(self.block(start, size, align))
    }

    /// Makes room for a call. Its own memory starts at `start`, and has `own` bytes, all
    /// without a value but those of `given`. After them are `next` bytes for what it gives
    /// to the calls that it makes, whose own memory starts there. All of these are whole
    /// words.
    pub fn enter(&mut self, start: usize, [own, next]: [usize; 2], given: Range<usize>) -> Run<()> {
        let end = start.saturating_add(own).saturating_add(next);
        if !self.has_room(end.saturating_sub(self.stack_end)) {
            return Err(Why::OutOfMemory.into());
        }
        self.stack_end = end;
        if end > start {
            let bytes = self.space_mut(Space::Stack);
            bytes.reserve(end);
            bytes.clear(start, given.start);
            bytes.clear(start + given.end, own - given.end);
        }
        Ok(())
    }

    /// The `size` bytes of the stack from `at` on, which are of a call that runs or of one
    /// that ended last.
    #[inline]
    pub fn own(at: usize, size: usize) -> AtMut {
        AtMut(At { space: Space::Stack, at, size })
    }

    /// Makes a block of `size` bytes of the stack from `start` on, so that a pointer can be
    /// to it. Its number can still be told apart from its last uses.
    pub fn block(&mut self, start: usize, size: usize, align: u64) -> Pointer {
        let base = loop {
            let number = self.used;
            self.used += 1;
            let Some(last) = self.stack.get_mut(number) else { break To::Stack(number as u32).into() };
            match last.base.next() {
                Some(base) => break base,
                // A pointer to its last block still reaches nothing.
                None => last.size = 0,
            }
        };
        let space = Space::Stack;
        let block = Block { space, base, start, size, align, kept: None };
        match self.stack.get_mut(self.used - 1) {
            Some(last) => *last = block,
            None => self.stack.push(block),
        }
        Pointer { base, at: 0 }
    }

    /// `block` of what `own` gave.
    pub fn block_of(&mut self, own: AtMut, align: u64) -> Pointer {
        self.block(own.0.at, own.0.size, align)
    }

    /// Ends every block from `to` on.
    pub fn pop(&mut self, to: Top) {
        self.used = to.blocks;
        self.stack_end = to.end;
    }

    /// Ends the block that `pointer`, which `push` or `end` gave, is to. Gives the
    /// pointer to the next one in its place.
    pub fn end(&mut self, pointer: Pointer) -> Pointer {
        let To::Stack(number) = pointer.base.to() else { return pointer };
        let block = &mut self.stack[number as usize];
        let (start, size, align) = (block.start, block.size, block.align);
        let next = block.base.next();
        if let Some(base) = next {
            block.base = base;
        }
        if next.is_none() {
            block.size = 0;
        }
        self.space_mut(Space::Stack).clear(start, size);
        match next {
            Some(base) => Pointer { base, at: 0 },
            None => self.block(start, size, align),
        }
    }

    // ---------------------------------------------------------------------
    // The heap

    /// A new block, which has no value yet. `None` when there is not so much memory.
    pub fn alloc(&mut self, size: u64, align: u64) -> Run<Option<Pointer>> {
        if (size == 0) || !align.is_power_of_two() {
            return Err(Undefined::WrongLayout.into());
        }
        let size = usize::try_from(size).unwrap_or(usize::MAX);
        if !self.has_room(size) {
            return Ok(None);
        }
        self.taken += size;
        let room = room_of(size);
        let block = match self.free.get_mut(&room).and_then(Vec::pop) {
            Some(number) => &mut self.heap[number as usize],
            None => {
                let start = self.heap_end;
                self.heap_end += room;
                let base = To::Heap(self.heap.len() as u32).into();
                let space = Space::Heap;
                self.heap.push(Block { space, base, start, size, align, kept: None });
                let end = self.heap_end;
                self.space_mut(Space::Heap).reserve(end);
                let last = self.heap.len() - 1;
                &mut self.heap[last]
            }
        };
        block.size = size;
        block.align = align;
        let (base, start) = (block.base, block.start);
        self.space_mut(Space::Heap).clear(start, size);
        Ok(Some(Pointer { base, at: 0 }))
    }

    /// Whether `pointer` is to the start of a live block of the heap, which was made
    /// with this size and alignment.
    pub fn check_freed(&self, pointer: Pointer, size: u64, align: u64) -> Run<()> {
        let (To::Heap(_), 0) = (pointer.base.to(), pointer.at) else {
            return Err(Undefined::NotABlock.into());
        };
        let block = self.find(pointer.base)?;
        if block.kept.is_some() {
            return Err(Undefined::KeptBlock.into());
        }
        match ((block.size as u64) == size) && (block.align == align) {
            true => Ok(()),
            false => Err(Undefined::WrongLayout.into()),
        }
    }

    pub fn free(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<()> {
        self.check_freed(pointer, size, align)?;
        let To::Heap(number) = pointer.base.to() else { return Ok(()) };
        let block = &mut self.heap[number as usize];
        self.taken -= block.size;
        let next = block.base.next();
        block.base = next.unwrap_or(Base::NONE);
        let room = room_of(block.size);
        if next.is_some() {
            self.free.entry(room).or_default().push(number);
        }
        Ok(())
    }

    /// Makes a live block of the heap static data when the value that leads to it is
    /// kept. Nothing writes to it from now on.
    pub fn make_static(&mut self, pointer: Pointer, changes: bool) -> Run<()> {
        if let To::Heap(number) = pointer.base.to() {
            self.find(pointer.base)?;
            self.heap[number as usize].kept = Some(Kept { changes, data: None });
        }
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Uses

    /// The block that a pointer with `base` is into.
    #[inline]
    fn find(&self, base: Base) -> Run<&Block> {
        let block = match base.to() {
            To::Stack(number) => self.stack[..self.used].get(number as usize),
            To::Heap(number) => self.heap.get(number as usize),
            To::Data(id) => self.data.get(id.0 as usize),
            // Whoever uses a static finds its data first.
            To::Nothing | To::Static(_) | To::Fn(_) | To::Foreign(_) | To::Vtable(_) => None,
        };
        match block {
            Some(block) if block.base == base => Ok(block),
            _ => Err(no_block(base)),
        }
    }

    /// The size of the block that `pointer` is into.
    pub fn size_of(&self, pointer: Pointer) -> Run<u64> {
        Ok(self.find(pointer.base)?.size as u64)
    }

    /// Where `pointer` is to, for a read of `size` bytes.
    #[inline]
    pub fn reach(&self, pointer: Pointer, size: u64, align: u64) -> Run<At> {
        let block = self.find(pointer.base)?;
        let at = block.part(pointer.at, size, align)?;
        match (block.space, block.kept) {
            (Space::Data, Some(Kept { changes: true, .. })) => {
                Err(Why::ChangingStatic("static data".to_string()).into())
            }
            _ => Ok(at),
        }
    }

    /// Where `pointer` is to, for a write of `size` bytes.
    #[inline]
    pub fn reach_mut(&self, pointer: Pointer, size: u64, align: u64) -> Run<AtMut> {
        let block = self.find(pointer.base)?;
        let at = block.part(pointer.at, size, align)?;
        match block.kept {
            None => Ok(AtMut(at)),
            Some(_) => Err(Undefined::WritesStatic.into()),
        }
    }

    /// The number there, of at most eight bytes.
    #[inline]
    pub fn number(&self, at: At) -> Run<u64> {
        readable(self.space(at.space).number(at.at, at.size))
    }

    /// The pointer that the eight bytes there are.
    pub fn pointer(&self, at: At) -> Run<Pointer> {
        readable(self.space(at.space).pointer(at.part(0, self.word()).at))
    }

    /// The bytes there, none of which is of a pointer.
    pub fn bytes(&self, at: At) -> Run<&[u8]> {
        let bytes = self.space(at.space);
        readable(bytes.check(at.at, at.size))?;
        Ok(bytes.bytes(at.at..(at.at + at.size)))
    }

    #[inline]
    pub fn set_number(&mut self, at: AtMut, number: u64) {
        let AtMut(at) = at;
        self.space_mut(at.space).set_number(at.at, at.size, number);
    }

    pub fn set_pointer(&mut self, at: AtMut, pointer: Pointer) {
        let AtMut(at) = at.part(0, self.word());
        self.space_mut(at.space).set_pointer(at.at, pointer);
    }

    pub fn set_zero(&mut self, at: AtMut) {
        let AtMut(at) = at;
        self.space_mut(at.space).set_zero(at.at, at.size);
    }

    /// Takes the value away.
    pub fn forget(&mut self, at: AtMut) {
        let AtMut(at) = at;
        self.space_mut(at.space).forget(at.at, at.size);
    }

    /// Copies all that is at `from`. The two may overlap.
    pub fn copy(&mut self, to: AtMut, from: At) {
        let AtMut(to) = to.part(0, from.size);
        self.copy_to(to, from);
    }

    fn copy_to(&mut self, to: At, from: At) {
        if to.space == from.space {
            self.space_mut(to.space).copy(to.at, from.at, from.size);
            return;
        }
        // It is taken out, so that the other can be read beside it.
        let nothing = Bytes::for_pointers(self.word());
        let mut target = std::mem::replace(self.space_mut(to.space), nothing);
        target.copy_from(to.at, self.space(from.space), from.at, from.size);
        *self.space_mut(to.space) = target;
    }

    // ---------------------------------------------------------------------
    // Static data

    fn new_data(&mut self, size: usize, align: u64, changes: bool) -> (DataId, At) {
        let id = DataId(self.data.len() as u32);
        let start = self.space(Space::Data).len();
        self.space_mut(Space::Data).reserve(start + size);
        let kept = Some(Kept { changes, data: Some(id) });
        let base = To::Data(id).into();
        let space = Space::Data;
        self.data.push(Block { space, base, start, size, align, kept });
        (id, At { space, at: start, size })
    }

    /// Static data that holds `bytes`.
    pub fn new_bytes(&mut self, bytes: &[u8]) -> DataId {
        let (id, at) = self.new_data(bytes.len(), 1, false);
        self.space_mut(Space::Data).write(at.at, bytes);
        id
    }

    /// Static data that holds a reference to `bytes`, a slice.
    pub fn new_slice(&mut self, bytes: &[u8]) -> DataId {
        let behind = Pointer::to(To::Data(self.new_bytes(bytes)));
        let word = self.word();
        let (id, at) = self.new_data(2 * word, word as u64, false);
        let data = self.space_mut(Space::Data);
        data.set_pointer(at.at, behind);
        data.set_number(at.at + word, word, bytes.len() as u64);
        id
    }

    /// Static data that holds `size` bytes: those from the byte `from` on of `of`.
    pub fn new_part(&mut self, of: Option<DataId>, from: usize, size: usize, align: u64) -> DataId {
        let (id, at) = self.new_data(size, align, false);
        if let Some(of) = of {
            let start = self.data[of.0 as usize].start + from;
            self.copy_to(at, At { at: start, ..at });
        }
        id
    }

    /// Writes a number of `size` bytes to static data that nothing has read yet.
    pub fn put_number(&mut self, data: DataId, at: usize, size: usize, number: u64) {
        let start = self.data[data.0 as usize].start;
        self.space_mut(Space::Data).set_number(start + at, size, number);
    }

    /// Writes a pointer to static data that nothing has read yet.
    pub fn put_pointer(&mut self, data: DataId, at: usize, pointer: Pointer) {
        let start = self.data[data.0 as usize].start;
        self.space_mut(Space::Data).set_pointer(start + at, pointer);
    }

    /// Makes static data of the block that `pointer` is to, and of each block of the
    /// heap that it leads to, all of which `make_static` was called for.
    pub fn keep(&mut self, pointer: Pointer, changes: bool) -> Run<DataId> {
        let first = self.keep_block(pointer.base, changes)?;
        let mut waiting = vec![first];
        while let Some(id) = waiting.pop() {
            let Block { start, size, .. } = self.data[id.0 as usize];
            let links: Vec<usize> = self.space(Space::Data).pointers(start..(start + size)).collect();
            for at in links {
                let Pointer { base, .. } = readable(self.space(Space::Data).pointer(at))?;
                let number = match base.to() {
                    To::Stack(_) => return Err(Why::LocalEnds.into()),
                    To::Heap(number) => number as usize,
                    _ => continue,
                };
                let block = self.heap.get(number).filter(|block| block.base == base);
                let Some(kept) = block.and_then(|block| block.kept) else { return Err(Why::HeapEnds.into()) };
                let own = match kept.data {
                    Some(known) => known,
                    None => {
                        let own = self.keep_block(base, kept.changes)?;
                        self.heap[number].kept = Some(Kept { data: Some(own), ..kept });
                        waiting.push(own);
                        own
                    }
                };
                self.space_mut(Space::Data).set_base(at, To::Data(own).into());
            }
        }
        Ok(first)
    }

    fn keep_block(&mut self, base: Base, changes: bool) -> Run<DataId> {
        let &Block { space, start, size, align, .. } = self.find(base)?;
        let (id, at) = self.new_data(size, align, changes);
        self.copy_to(at, At { space, at: start, size });
        self.space_mut(Space::Data).blank(at.at..(at.at + size));
        Ok(id)
    }

    /// What `id` is.
    pub fn data(&self, id: DataId) -> Data<'_> {
        Data {
            space: self.space(Space::Data),
            block: &self.data[id.0 as usize],
        }
    }
}

/// Static data: a value computed at compile time.
#[derive(Clone, Copy)]
pub struct Data<'a> {
    space: &'a Bytes,
    block: &'a Block,
}

impl<'a> Data<'a> {
    pub fn align(self) -> u64 {
        self.block.align
    }

    /// Whether it has an `UnsafeCell`, so it is in memory that can be written.
    pub fn changes(self) -> bool {
        self.block.kept.is_some_and(|kept| kept.changes)
    }

    /// All of its bytes. Those without a value are 0, and those of a pointer are its
    /// offset in its block.
    pub fn bytes(self) -> &'a [u8] {
        let Block { start, size, .. } = *self.block;
        self.space.bytes(start..(start + size))
    }

    /// The number in the `size` bytes at `at`, at most eight. `None` when there is
    /// none.
    pub fn number(self, at: usize, size: usize) -> Option<u64> {
        let is_in = (at + size) <= self.block.size;
        is_in.then(|| self.space.number(self.block.start + at, size).ok())?
    }

    /// The pointer, or the number, in the word at `at`.
    pub fn pointer(self, at: usize) -> Option<Pointer> {
        let is_in = (at + self.space.word()) <= self.block.size;
        is_in.then(|| self.space.pointer(self.block.start + at).ok())?
    }

    /// Each pointer that it has and where, in order.
    pub fn pointers(self) -> impl Iterator<Item = (usize, Pointer)> + 'a {
        let Block { start, size, .. } = *self.block;
        let all = self.space.pointers(start..(start + size));
        all.filter_map(move |at| Some((at - start, self.pointer(at - start)?)))
    }
}

/// How many bytes there is room for in a block of the heap of `size` bytes: a few
/// more, so that a later one of nearly the same size fits.
fn room_of(size: usize) -> usize {
    size.next_multiple_of((size.next_power_of_two() / 8).max(NUMBER))
}

fn readable<T>(found: Result<T, Unreadable>) -> Run<T> {
    found.map_err(|what| {
        match what {
            Unreadable::Unknown => Undefined::NoValue,
            Unreadable::Pointer => Undefined::PointerBytes,
        }
        .into()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn new() -> (Memory, Before) {
        let mut memory = Memory::for_pointers(8);
        let before = memory.begin(1 << 20);
        (memory, before)
    }

    fn why<T: std::fmt::Debug>(found: Run<T>) -> Why {
        match found.expect_err("it is wrong") {
            Stop::Why(why) => why,
            Stop::Failed => panic!("it says why"),
        }
    }

    fn write(memory: &mut Memory, pointer: Pointer, number: u64) -> Run<()> {
        let at = memory.reach_mut(pointer, 8, 8)?;
        memory.set_number(at, number);
        Ok(())
    }

    fn read(memory: &Memory, pointer: Pointer) -> Run<u64> {
        memory.number(memory.reach(pointer, 8, 8)?)
    }

    fn point(memory: &mut Memory, from: Pointer, to: Pointer) -> Run<()> {
        let at = memory.reach_mut(from, 8, 8)?;
        memory.set_pointer(at, to);
        Ok(())
    }

    fn alloc(memory: &mut Memory, size: u64) -> Pointer {
        let made = memory.alloc(size, 8).expect("the layout is right");
        made.expect("there is room")
    }

    #[test]
    fn a_pointer_ends_with_its_block() -> Run<()> {
        let (mut memory, _) = new();
        let top = memory.top();
        let first = memory.push(8, 8)?;
        assert_eq!(why(read(&memory, first)), Undefined::NoValue.into());
        write(&mut memory, first, 1)?;
        let again = memory.end(first);
        assert_eq!(why(read(&memory, first)), Undefined::EndedLocal.into());
        assert_eq!(why(read(&memory, again)), Undefined::NoValue.into());
        memory.pop(top);
        assert_eq!(why(read(&memory, again)), Undefined::EndedLocal.into());
        let other = memory.push(8, 8)?;
        write(&mut memory, other, 2)?;
        assert_eq!(why(read(&memory, again)), Undefined::EndedLocal.into());

        let first = alloc(&mut memory, 24);
        write(&mut memory, first.plus(16), 3)?;
        assert_eq!(why(memory.free(first, 16, 8)), Undefined::WrongLayout.into());
        assert_eq!(why(memory.free(first.plus(8), 24, 8)), Undefined::NotABlock.into());
        memory.free(first, 24, 8)?;
        let second = alloc(&mut memory, 24);
        assert_eq!(second.base.to(), first.base.to(), "its memory is used again");
        assert_eq!(why(read(&memory, first.plus(16))), Undefined::Freed.into());
        assert_eq!(why(memory.free(first, 24, 8)), Undefined::Freed.into());
        assert_eq!(why(read(&memory, second.plus(16))), Undefined::NoValue.into());
        Ok(())
    }

    /// A number that was used up is not given to another block.
    #[test]
    fn a_number_that_was_used_up_is_left() -> Run<()> {
        let (mut memory, _) = new();
        let top = memory.top();
        let mut last = memory.push(8, 8)?;
        last.base = last.base.last();
        memory.stack[0].base = last.base;
        let next = memory.end(last);
        write(&mut memory, next, 1)?;
        assert!(read(&memory, last).is_err());
        assert_eq!(read(&memory, next)?, 1);
        memory.pop(top);
        assert_eq!(memory.taken, 0);
        let other = memory.push(8, 8)?;
        write(&mut memory, other, 2)?;
        assert!(read(&memory, last).is_err() && read(&memory, next).is_err());
        assert_eq!(read(&memory, other)?, 2);

        let mut last = alloc(&mut memory, 8);
        last.base = last.base.last();
        memory.heap[0].base = last.base;
        memory.free(last, 8, 8)?;
        assert_ne!(alloc(&mut memory, 8).base.to(), last.base.to());
        assert_eq!(why(read(&memory, last)), Undefined::Freed.into());
        Ok(())
    }

    #[test]
    fn a_use_is_in_the_block_and_aligned() -> Run<()> {
        let (mut memory, _) = new();
        let own = memory.push(12, 4)?;
        let next = memory.push(8, 8)?;
        write(&mut memory, next, 5)?;
        let out = Undefined::OutOfBlock { start: 8, end: 16, size: 12 };
        assert_eq!(why(memory.reach(own.plus(8), 8, 4)), out.into());
        assert_eq!(why(memory.reach(own, 8, 8)), Undefined::Misaligned(8).into());
        assert_eq!(why(memory.reach(own.plus(2), 4, 4)), Undefined::Misaligned(4).into());
        assert_eq!(why(read(&memory, Pointer::number(8))), Undefined::Dangling.into());
        assert_eq!(read(&memory, next)?, 5);
        Ok(())
    }

    /// The value and the heap blocks that it leads to are kept, each once.
    #[test]
    fn what_a_value_leads_to_is_kept() -> Run<()> {
        let (mut memory, before) = new();
        let own = memory.push(16, 8)?;
        let (first, second) = (alloc(&mut memory, 8), alloc(&mut memory, 16));
        point(&mut memory, own, first)?;
        point(&mut memory, own.plus(8), second)?;
        point(&mut memory, first, second.plus(8))?;
        // They lead to each other.
        point(&mut memory, second, first)?;
        write(&mut memory, second.plus(8), 7)?;
        assert_eq!(why(memory.keep(own, false)), Why::HeapEnds);
        memory.make_static(first, true)?;
        memory.make_static(second, false)?;
        assert_eq!(
            why(write(&mut memory, second.plus(8), 8)),
            Undefined::WritesStatic.into()
        );
        assert_eq!(why(memory.free(second, 16, 8)), Undefined::KeptBlock.into());
        let id = memory.keep(own, false)?;
        let twice = memory.keep(own, false)?;
        memory.finish(before);

        let data = memory.data(id);
        let ends: Vec<Pointer> = data.pointers().map(|(_, pointer)| pointer).collect();
        let [To::Data(first), To::Data(second)] = [ends[0].base.to(), ends[1].base.to()] else {
            panic!("it is all static data");
        };
        assert_eq!(memory.data(twice).pointer(0), Some(ends[0]));
        assert!(memory.data(first).changes() && !memory.data(second).changes());
        assert_eq!(memory.data(first).pointer(0), Some(ends[1].plus(8)));
        assert_eq!(memory.data(second).pointer(0), Some(ends[0]));
        assert_eq!(memory.data(second).number(8, 8), Some(7));
        assert_eq!(memory.data(second).number(12, 8), None);
        Ok(())
    }

    #[test]
    fn an_evaluation_gives_back_what_it_made() -> Run<()> {
        let (mut memory, _) = new();
        let outer = memory.push(8, 8)?;
        write(&mut memory, outer, 1)?;
        let block = alloc(&mut memory, 8);
        let freed = alloc(&mut memory, 8);
        write(&mut memory, block, 2)?;
        memory.free(freed, 8, 8)?;

        let before = memory.begin(32);
        assert!(memory.push(33, 8).is_err());
        assert!(memory.alloc(33, 8)?.is_none());
        let inner = alloc(&mut memory, 16);
        write(&mut memory, inner, 3)?;
        let own = memory.push(16, 8)?;
        write(&mut memory, own, 4)?;
        memory.finish(before);

        assert_eq!((read(&memory, outer)?, read(&memory, block)?), (1, 2));
        assert_eq!(why(read(&memory, own)), Undefined::EndedLocal.into());
        assert_eq!(alloc(&mut memory, 8).base.to(), freed.base.to());
        Ok(())
    }
}
