//! Lists of nodes or ids kept in arenas instead of a `Vec` each.
//!
//! - `List<T>`: a run of `T`s in some arena, `Copy` and two words wide.
//! - `ListArena<T>`: an append-only arena of runs, built on a scratch stack
//!   so lists can nest while they are built. The AST keeps its child lists
//!   in these. `Types` keeps its own, which also store each distinct run
//!   once (`sema::intern::Lists`).

use std::{
    hash::{Hash, Hasher},
    marker::PhantomData,
    ops::Range,
};

/// A run of `T`s in an arena: where it starts and how long it is. Lists
/// compare and hash by where they are, which is equality of contents in an
/// arena that stores each distinct run once (`sema::intern::Lists`).
pub struct List<T> {
    start: u32,
    len: u32,
    _of: PhantomData<fn() -> T>,
}

impl<T> Clone for List<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for List<T> {}

impl<T> PartialEq for List<T> {
    fn eq(&self, other: &Self) -> bool {
        (self.start == other.start) && (self.len == other.len)
    }
}

impl<T> Eq for List<T> {}

impl<T> Hash for List<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.start.hash(state);
        self.len.hash(state);
    }
}

impl<T> PartialOrd for List<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<T> Ord for List<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.start, self.len).cmp(&(other.start, other.len))
    }
}

impl<T> std::fmt::Debug for List<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "List({}..+{})", self.start, self.len)
    }
}

impl<T> Default for List<T> {
    fn default() -> Self {
        List::EMPTY
    }
}

impl<T> List<T> {
    /// The empty list, of every element type.
    pub const EMPTY: List<T> = List { start: 0, len: 0, _of: PhantomData };

    /// Where the list starts in its arena, and its length.
    pub fn parts(self) -> (u32, u32) {
        (self.start, self.len)
    }

    /// The list at `start` of `len` elements, as an arena gives it.
    pub fn from_parts((start, len): (u32, u32)) -> List<T> {
        List { start, len, _of: PhantomData }
    }

    #[inline]
    pub fn len(self) -> usize {
        self.len as usize
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    /// The indices of its elements in its arena.
    #[inline]
    pub fn range(self) -> Range<usize> {
        let start = self.start as usize;
        start..(start + self.len())
    }
}

/// Runs of `T`s, appended and never removed except by `truncate`.
#[derive(Clone, Debug)]
pub struct ListArena<T> {
    items: Vec<T>,
    scratch: Vec<T>,
}

impl<T> Default for ListArena<T> {
    fn default() -> Self {
        ListArena { items: Vec::new(), scratch: Vec::new() }
    }
}

/// The lengths of a `ListArena`'s items and scratch stack at one moment,
/// to go back to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaMark {
    items: usize,
    scratch: usize,
}

impl<T: Copy> ListArena<T> {
    #[inline]
    pub fn get(&self, list: List<T>) -> &[T] {
        &self.items[list.range()]
    }

    #[inline]
    pub fn get_mut(&mut self, list: List<T>) -> &mut [T] {
        &mut self.items[list.range()]
    }

    /// A list holding `values`.
    pub fn alloc(&mut self, values: &[T]) -> List<T> {
        let start = self.items.len() as u32;
        self.items.extend_from_slice(values);
        List::from_parts((start, values.len() as u32))
    }

    /// Where a new list starts on the scratch stack; `push` adds to it and
    /// `finish` moves it into the arena. A list started while another is
    /// being built finishes first, so the two never mix.
    #[inline]
    pub fn begin(&self) -> usize {
        self.scratch.len()
    }

    #[inline]
    pub fn push(&mut self, value: T) {
        self.scratch.push(value);
    }

    /// The list of the values pushed since `at`.
    pub fn finish(&mut self, at: usize) -> List<T> {
        let start = self.items.len() as u32;
        let len = (self.scratch.len() - at) as u32;
        self.items.extend(self.scratch.drain(at..));
        List::from_parts((start, len))
    }

    pub fn mark(&self) -> ArenaMark {
        ArenaMark {
            items: self.items.len(),
            scratch: self.scratch.len(),
        }
    }

    /// Drops every list made and every value pushed since `mark`.
    pub fn truncate(&mut self, mark: ArenaMark) {
        self.items.truncate(mark.items);
        self.scratch.truncate(mark.scratch);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_lists_are_kept_apart() {
        let mut arena = ListArena::default();
        let outer = arena.begin();
        arena.push(1u32);
        let inner = arena.begin();
        arena.push(7);
        let inner = arena.finish(inner);
        arena.push(2);
        let outer = arena.finish(outer);
        assert_eq!(arena.get(inner), &[7]);
        assert_eq!(arena.get(outer), &[1, 2]);
        let mark = arena.mark();
        let more = arena.begin();
        arena.push(9);
        arena.truncate(mark);
        assert_eq!(arena.begin(), more);
        assert_eq!(arena.alloc(&[]), List::from_parts((3, 0)));
    }
}
