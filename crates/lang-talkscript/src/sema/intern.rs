use std::collections::HashMap;
use std::hash::Hash;

/// Dense `u32` index into a side table.
pub trait Idx: Copy + Eq + Hash {
    fn from_usize(index: usize) -> Self;
    fn index(self) -> usize;
}

macro_rules! define_idx {
    ($name:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(u32);

        impl $crate::sema::intern::Idx for $name {
            fn from_usize(index: usize) -> Self {
                Self(u32::try_from(index).expect("index space exhausted"))
            }

            fn index(self) -> usize {
                self.0 as usize
            }
        }
    };
}

pub(crate) use define_idx;

/// Hash-consing table: equal values always receive the same index.
#[derive(Debug)]
pub struct InternTable<I: Idx, T: Clone + Eq + Hash> {
    map: HashMap<T, I>,
    values: Vec<T>,
}

impl<I: Idx, T: Clone + Eq + Hash> Default for InternTable<I, T> {
    fn default() -> Self {
        Self { map: HashMap::new(), values: Vec::new() }
    }
}

impl<I: Idx, T: Clone + Eq + Hash> InternTable<I, T> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn intern(&mut self, value: T) -> I {
        if let Some(&id) = self.map.get(&value) {
            return id;
        }
        let id = I::from_usize(self.values.len());
        self.values.push(value.clone());
        self.map.insert(value, id);
        id
    }

    pub fn get(&self, id: I) -> &T {
        &self.values[id.index()]
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
}
