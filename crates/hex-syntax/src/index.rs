//! Tables keyed by dense ids. Every id in the compiler is an index into an
//! arena, so a table that has an entry for most ids of some range is a
//! vector indexed by id rather than a hash map: no hashing, no rehashing,
//! and neighbouring ids are neighbours in memory.
//!
//! - `Idx`: an id that is an index.
//! - `IdMap<I, T>`: values for the ids of one range, such as the
//!   expressions of one body. The range grows to fit what is inserted.

use std::{fmt, marker::PhantomData, ops::Index};

/// An id that is an index into an arena, numbered from 0.
pub trait Idx: Copy + Eq {
    fn index(self) -> usize;
    fn from_index(index: usize) -> Self;
}

/// Values for some ids, stored in a vector covering the ids from the
/// lowest to the highest inserted. An id below the range grows it at the
/// front, with room to spare, so ids inserted in any order cost amortized
/// constant time.
pub struct IdMap<I, T> {
    /// The id of `slots[0]`.
    first: usize,
    slots: Vec<Option<T>>,
    len: usize,
    _id: PhantomData<fn(I) -> I>,
}

impl<I, T> Default for IdMap<I, T> {
    fn default() -> Self {
        IdMap {
            first: 0,
            slots: Vec::new(),
            len: 0,
            _id: PhantomData,
        }
    }
}

impl<I: Idx, T> IdMap<I, T> {
    pub fn new() -> Self {
        IdMap::default()
    }

    #[inline]
    fn slot(&self, id: I) -> Option<usize> {
        id.index().checked_sub(self.first).filter(|&at| at < self.slots.len())
    }

    #[inline]
    pub fn get(&self, id: &I) -> Option<&T> {
        self.slot(*id).and_then(|at| self.slots[at].as_ref())
    }

    #[inline]
    pub fn get_mut(&mut self, id: &I) -> Option<&mut T> {
        self.slot(*id).and_then(|at| self.slots[at].as_mut())
    }

    #[inline]
    pub fn contains_key(&self, id: &I) -> bool {
        self.get(id).is_some()
    }

    /// Sets the value of `id`, giving back the one it replaces.
    pub fn insert(&mut self, id: I, value: T) -> Option<T> {
        let index = id.index();
        if self.slots.is_empty() {
            self.first = index;
        } else if index < self.first {
            // Grow at the front by at least the current size, so a run of
            // descending ids does not move the slots each time.
            let spare = self.slots.len().max(self.first - index);
            let first = self.first.saturating_sub(spare).min(index);
            let mut slots = Vec::with_capacity((self.first - first) + self.slots.len());
            slots.resize_with(self.first - first, || None);
            slots.append(&mut self.slots);
            self.slots = slots;
            self.first = first;
        }
        let at = index - self.first;
        if at >= self.slots.len() {
            self.slots.resize_with(at + 1, || None);
        }
        let old = self.slots[at].replace(value);
        if old.is_none() {
            self.len += 1;
        }
        old
    }

    pub fn remove(&mut self, id: &I) -> Option<T> {
        let old = self.slot(*id).and_then(|at| self.slots[at].take());
        if old.is_some() {
            self.len -= 1;
        }
        old
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Every id with a value, and the value, in ascending id order.
    pub fn iter(&self) -> Iter<'_, I, T> {
        Iter {
            first: self.first,
            slots: self.slots.iter().enumerate(),
            _id: PhantomData,
        }
    }

    pub fn keys(&self) -> impl Iterator<Item = I> + '_ {
        self.iter().map(|(id, _)| id)
    }

    pub fn values(&self) -> impl Iterator<Item = &T> + '_ {
        self.slots.iter().filter_map(Option::as_ref)
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut T> + '_ {
        self.slots.iter_mut().filter_map(Option::as_mut)
    }
}

impl<I: Idx, T> Index<&I> for IdMap<I, T> {
    type Output = T;

    #[track_caller]
    fn index(&self, id: &I) -> &T {
        self.get(id).expect("the id has a value in the table")
    }
}

impl<I: Idx, T: Clone> Clone for IdMap<I, T> {
    fn clone(&self) -> Self {
        IdMap {
            first: self.first,
            slots: self.slots.clone(),
            len: self.len,
            _id: PhantomData,
        }
    }
}

impl<I: Idx + fmt::Debug, T: fmt::Debug> fmt::Debug for IdMap<I, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<I: Idx, T: PartialEq> PartialEq for IdMap<I, T> {
    fn eq(&self, other: &Self) -> bool {
        (self.len == other.len) && self.iter().all(|(id, value)| other.get(&id) == Some(value))
    }
}

impl<I: Idx, T: Eq> Eq for IdMap<I, T> {}

/// The ids with a value in an `IdMap`, with their values, in order.
pub struct Iter<'a, I, T> {
    first: usize,
    slots: std::iter::Enumerate<std::slice::Iter<'a, Option<T>>>,
    _id: PhantomData<fn(I) -> I>,
}

impl<'a, I: Idx, T> Iterator for Iter<'a, I, T> {
    type Item = (I, &'a T);

    fn next(&mut self) -> Option<(I, &'a T)> {
        for (at, slot) in self.slots.by_ref() {
            if let Some(value) = slot {
                return Some((I::from_index(self.first + at), value));
            }
        }
        None
    }
}

impl<'a, I: Idx, T> IntoIterator for &'a IdMap<I, T> {
    type Item = (I, &'a T);
    type IntoIter = Iter<'a, I, T>;

    fn into_iter(self) -> Iter<'a, I, T> {
        self.iter()
    }
}

/// Implements `Idx` for a tuple struct over a `u32`.
#[macro_export]
macro_rules! idx {
    ($id:ty) => {
        impl $crate::index::Idx for $id {
            #[inline]
            fn index(self) -> usize {
                self.0 as usize
            }

            #[inline]
            fn from_index(index: usize) -> Self {
                Self(index as u32)
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Id(u32);
    idx!(Id);

    #[test]
    fn values_are_kept_by_id_in_any_order() {
        let mut map = IdMap::new();
        for n in [50u32, 10, 70, 11, 0, 49] {
            map.insert(Id(n), n * 2);
        }
        assert_eq!(map.len(), 6);
        assert_eq!(map[&Id(10)], 20);
        assert_eq!(map.get(&Id(12)), None);
        assert_eq!(map.get(&Id(71)), None);
        let ids: Vec<u32> = map.keys().map(|id| id.0).collect();
        assert_eq!(ids, [0, 10, 11, 49, 50, 70]);
        assert_eq!(map.insert(Id(10), 1), Some(20));
        assert_eq!(map.remove(&Id(10)), Some(1));
        assert_eq!(map.len(), 5);
    }
}
