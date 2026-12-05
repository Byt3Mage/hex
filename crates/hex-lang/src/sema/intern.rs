//! Storage that keeps each distinct value once, so equal values have equal
//! ids and comparing them never looks inside.
//!
//! - `Interner<T>`: single values, named by a `u32` index.
//! - `Lists<T>`: runs of values, named by `(start, len)` in one arena.
//!   Lists are built on a scratch stack, so a list can be assembled while
//!   other lists are built and interned: each nested build finishes before
//!   the outer one pushes its next item.
//!
//! Both find values through `Table`, an open-addressing table of indices
//! that compares through the stored values, so no value is stored twice.

use std::hash::{Hash, Hasher};

/// A fast, deterministic hasher for interned values (the Fx hash).
#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

const SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

impl FxHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(SEED);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
    }

    #[inline]
    fn write_u8(&mut self, n: u8) {
        self.add(u64::from(n));
    }

    #[inline]
    fn write_u32(&mut self, n: u32) {
        self.add(u64::from(n));
    }

    #[inline]
    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }

    #[inline]
    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

/// The Fx hash of `value`.
pub fn hash_of<T: Hash + ?Sized>(value: &T) -> u64 {
    let mut hasher = FxHasher::default();
    value.hash(&mut hasher);
    hasher.finish()
}

/// An open-addressing set of indices. Each slot holds an index plus one,
/// or 0 when empty. The hash of each index is kept by the caller, in
/// `hashes`, so growing never asks for a value again.
#[derive(Clone, Debug, Default)]
struct Table {
    slots: Vec<u32>,
}

impl Table {
    /// The index whose value `same` accepts, among those with `hash`.
    fn find(&self, hash: u64, hashes: &[u64], same: impl Fn(u32) -> bool) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut at = (hash as usize) & mask;
        loop {
            match self.slots[at] {
                0 => return None,
                slot => {
                    let index = slot - 1;
                    if (hashes[index as usize] == hash) && same(index) {
                        return Some(index);
                    }
                }
            }
            at = (at + 1) & mask;
        }
    }

    /// Adds `index`, whose hash is `hashes[index]`, growing to keep the
    /// table at most half full.
    fn insert(&mut self, index: u32, hashes: &[u64]) {
        if (hashes.len() * 2) > self.slots.len() {
            let size = (self.slots.len() * 2).max(64);
            let old = std::mem::replace(&mut self.slots, vec![0; size]);
            for slot in old.into_iter().filter(|&slot| slot != 0) {
                self.place(slot - 1, hashes[(slot - 1) as usize]);
            }
        }
        self.place(index, hashes[index as usize]);
    }

    fn place(&mut self, index: u32, hash: u64) {
        let mask = self.slots.len() - 1;
        let mut at = (hash as usize) & mask;
        while self.slots[at] != 0 {
            at = (at + 1) & mask;
        }
        self.slots[at] = index + 1;
    }
}

/// Single values, each stored once and named by its index.
pub struct Interner<T> {
    items: Vec<T>,
    hashes: Vec<u64>,
    table: Table,
}

impl<T> Default for Interner<T> {
    fn default() -> Self {
        Interner {
            items: Vec::new(),
            hashes: Vec::new(),
            table: Table::default(),
        }
    }
}

impl<T: Hash + Eq> Interner<T> {
    /// The index of `value`, adding it on first use.
    pub fn intern(&mut self, value: T) -> u32 {
        let hash = hash_of(&value);
        let items = &self.items;
        if let Some(index) = self
            .table
            .find(hash, &self.hashes, |index| items[index as usize] == value)
        {
            return index;
        }
        let index = self.items.len() as u32;
        self.items.push(value);
        self.hashes.push(hash);
        self.table.insert(index, &self.hashes);
        index
    }

    #[inline]
    pub fn get(&self, index: u32) -> &T {
        &self.items[index as usize]
    }
}

/// Runs of values in one arena, each distinct run stored once and named
/// by where it starts and how long it is. The empty run is `(0, 0)`.
#[derive(Clone, Debug)]
pub struct Lists<T> {
    items: Vec<T>,
    /// `(start, len)` of each distinct run, in the order interned.
    runs: Vec<(u32, u32)>,
    hashes: Vec<u64>,
    table: Table,
    scratch: Vec<T>,
}

impl<T> Default for Lists<T> {
    fn default() -> Self {
        Lists {
            items: Vec::new(),
            runs: Vec::new(),
            hashes: Vec::new(),
            table: Table::default(),
            scratch: Vec::new(),
        }
    }
}

impl<T: Hash + Eq + Copy> Lists<T> {
    #[inline]
    pub fn get(&self, start: u32, len: u32) -> &[T] {
        &self.items[(start as usize)..((start + len) as usize)]
    }

    /// The `(start, len)` of a run equal to `values`, adding it on first
    /// use.
    pub fn intern(&mut self, values: &[T]) -> (u32, u32) {
        if values.is_empty() {
            return (0, 0);
        }
        let hash = hash_of(values);
        let (items, runs) = (&self.items, &self.runs);
        let same = |run: u32| {
            let (start, len) = runs[run as usize];
            items[(start as usize)..((start + len) as usize)] == *values
        };
        if let Some(run) = self.table.find(hash, &self.hashes, same) {
            return self.runs[run as usize];
        }
        let start = self.items.len() as u32;
        self.items.extend_from_slice(values);
        let run = self.runs.len() as u32;
        self.runs.push((start, values.len() as u32));
        self.hashes.push(hash);
        self.table.insert(run, &self.hashes);
        (start, values.len() as u32)
    }

    /// Where a new list starts on the scratch stack.
    #[inline]
    pub fn begin(&self) -> usize {
        self.scratch.len()
    }

    /// Adds `value` to the list being built.
    #[inline]
    pub fn push(&mut self, value: T) {
        self.scratch.push(value);
    }

    /// Interns the values pushed since `mark` and takes them off the
    /// scratch stack.
    pub fn finish(&mut self, mark: usize) -> (u32, u32) {
        let values = std::mem::take(&mut self.scratch);
        let run = self.intern(&values[mark..]);
        self.scratch = values;
        self.scratch.truncate(mark);
        run
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_values_share_an_index() {
        let mut interner = Interner::default();
        let ids: Vec<u32> = (0..1000u64).map(|n| interner.intern(n % 300)).collect();
        assert_eq!(ids[5], ids[305]);
        assert_ne!(ids[5], ids[6]);
        assert_eq!(*interner.get(ids[299]), 299);
    }

    #[test]
    fn equal_lists_share_a_run() {
        let mut lists = Lists::default();
        let a = lists.intern(&[1u32, 2, 3]);
        let b = lists.intern(&[1u32, 2, 3]);
        let c = lists.intern(&[1u32, 2]);
        assert_eq!(a, b);
        assert_ne!(a, c);
        assert_eq!(lists.intern(&[]), (0, 0));
        assert_eq!(lists.get(c.0, c.1), &[1, 2]);
    }

    #[test]
    fn nested_builds_do_not_mix() {
        let mut lists = Lists::default();
        let outer = lists.begin();
        lists.push(1u32);
        let inner = lists.begin();
        lists.push(7);
        lists.push(8);
        let inner = lists.finish(inner);
        lists.push(2);
        let outer = lists.finish(outer);
        assert_eq!(lists.get(inner.0, inner.1), &[7, 8]);
        assert_eq!(lists.get(outer.0, outer.1), &[1, 2]);
    }
}
