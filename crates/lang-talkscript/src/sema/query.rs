use std::{collections::HashMap, hash::Hash};

use super::{
    def::DefId,
    ty::{GenericArg, TyId},
};

#[derive(Clone, Debug)]
enum State<V> {
    InProgress,
    Done(V),
}

/// Outcome of starting a query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Begin<V> {
    /// Already computed.
    Cached(V),
    /// The same key is currently being computed further up the stack.
    Cycle,
    /// Marked in progress; the caller must `finish` or `abandon` it.
    Started,
}

/// Memoized results for one query kind, with in-progress tracking for
/// cycle detection.
#[derive(Debug)]
pub struct QueryCache<K, V> {
    states: HashMap<K, State<V>>,
}

impl<K, V> Default for QueryCache<K, V> {
    fn default() -> Self {
        Self { states: HashMap::new() }
    }
}

impl<K: Clone + Eq + Hash, V: Clone> QueryCache<K, V> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn begin(&mut self, key: &K) -> Begin<V> {
        match self.states.get(key) {
            Some(State::Done(value)) => Begin::Cached(value.clone()),
            Some(State::InProgress) => Begin::Cycle,
            None => {
                self.states.insert(key.clone(), State::InProgress);
                Begin::Started
            }
        }
    }

    pub fn finish(&mut self, key: K, value: V) {
        self.states.insert(key, State::Done(value));
    }

    /// Drops an in-progress entry so a later request recomputes it.
    pub fn abandon(&mut self, key: &K) {
        if matches!(self.states.get(key), Some(State::InProgress)) {
            self.states.remove(key);
        }
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        match self.states.get(key) {
            Some(State::Done(value)) => Some(value),
            _ => None,
        }
    }

    pub fn is_in_progress(&self, key: &K) -> bool {
        matches!(self.states.get(key), Some(State::InProgress))
    }
}

/// Identifies one in-flight query, for cycle reports.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum QueryKey {
    AdtFields(TyId),
    TypeFnResult { def: DefId, args: Vec<GenericArg> },
    Signature(DefId),
    ConstValue(DefId),
}

/// Stack of in-flight queries. On a cycle, `cycle` returns the chain that
/// leads back to the repeated key.
#[derive(Debug, Default)]
pub struct QueryStack {
    frames: Vec<QueryKey>,
}

impl QueryStack {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, key: QueryKey) {
        self.frames.push(key);
    }

    pub fn pop(&mut self) -> Option<QueryKey> {
        self.frames.pop()
    }

    pub fn depth(&self) -> usize {
        self.frames.len()
    }

    /// Frames from the first occurrence of `key` to the top of the stack.
    pub fn cycle(&self, key: &QueryKey) -> Vec<QueryKey> {
        match self.frames.iter().position(|frame| frame == key) {
            Some(start) => self.frames[start..].to_vec(),
            None => Vec::new(),
        }
    }
}
