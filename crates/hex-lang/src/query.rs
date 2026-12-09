//! A small memoizing query engine with cycle detection. A query is a
//! function from a `Copy` key to a cloneable value; `execute` computes it at
//! most once per key and reports a `Cycle` when a query asks for itself
//! while it is still running. The query tables live on the database type
//! (`db::Db`), one `Memo` per query. A query keyed by a dense id, such as a
//! `DefId`, keeps its results in a vector indexed by the id; any other key
//! is hashed.

/// A query key. `dense` gives its position in a vector for keys numbered
/// from 0 with few gaps, and `None` for keys that are hashed instead.
pub trait Key: Copy + Eq + Hash {
    fn dense(self) -> Option<usize> {
        None
    }
}

/// Implements `Key` for an id that is an index, stored densely.
#[macro_export]
macro_rules! dense_key {
    ($id:ty) => {
        impl $crate::query::Key for $id {
            #[inline]
            fn dense(self) -> Option<usize> {
                Some(self.0 as usize)
            }
        }
    };
}

impl Key for () {}
impl Key for u64 {}

use crate::fx::HashMap;
use std::hash::Hash;

/// A query that was asked for while it was already being computed. `frames`
/// runs from the first activation of the repeated query to the request that
/// closed the loop, so the first and last frames are equal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cycle<F> {
    pub frames: Vec<F>,
}

enum Slot<V> {
    Running,
    Done(V),
}

/// Memoized results of one query, keyed by its argument: in `dense` at
/// the key's index when it has one, and in `sparse` otherwise.
pub struct Memo<K, V> {
    dense: Vec<Option<Slot<V>>>,
    sparse: HashMap<K, Slot<V>>,
}

impl<K, V> Default for Memo<K, V> {
    fn default() -> Self {
        Self { dense: Vec::new(), sparse: HashMap::default() }
    }
}

impl<K: Key, V: Clone> Memo<K, V> {
    #[inline]
    fn slot(&self, key: K) -> Option<&Slot<V>> {
        match key.dense() {
            Some(index) => self.dense.get(index).and_then(Option::as_ref),
            None => self.sparse.get(&key),
        }
    }

    fn set(&mut self, key: K, slot: Slot<V>) {
        match key.dense() {
            Some(index) => {
                if index >= self.dense.len() {
                    self.dense.resize_with(index + 1, || None);
                }
                self.dense[index] = Some(slot);
            }
            None => {
                self.sparse.insert(key, slot);
            }
        }
    }

    /// The finished result for `key`, without computing it.
    pub fn peek(&self, key: &K) -> Option<V> {
        match self.slot(*key) {
            Some(Slot::Done(value)) => Some(value.clone()),
            _ => None,
        }
    }

    /// The number of finished results.
    pub fn len(&self) -> usize {
        let done = |slot: &Slot<V>| matches!(slot, Slot::Done(_));
        self.dense.iter().flatten().filter(|slot| done(slot)).count()
            + self.sparse.values().filter(|slot| done(slot)).count()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// The stack of queries currently being computed, and how many cycles
/// have been met so far.
pub struct Runtime<F> {
    active: Vec<F>,
    cycles: u64,
}

impl<F> Default for Runtime<F> {
    fn default() -> Self {
        Self { active: Vec::new(), cycles: 0 }
    }
}

impl<F> Runtime<F> {
    pub fn active(&self) -> &[F] {
        &self.active
    }

    /// How many times a query has been asked for while it was running.
    /// A caller that must not build on a stand-in result compares this
    /// before and after its work.
    pub fn cycles(&self) -> u64 {
        self.cycles
    }
}

/// A database whose queries run through `execute`.
pub trait QueryDb {
    /// Describes one query activation, for cycle reports.
    type Frame: Clone + PartialEq;

    fn runtime(&mut self) -> &mut Runtime<Self::Frame>;
}

/// Returns the memoized value of a query, computing it on first use.
///
/// `memo` selects the query's table inside `db`, and `compute` produces the
/// value; it may call other queries, including this one with other keys. If
/// `key` is already being computed further up the stack, nothing is computed
/// and the cycle is returned instead.
pub fn execute<D, K, V>(
    db: &mut D,
    key: K,
    frame: D::Frame,
    memo: fn(&mut D) -> &mut Memo<K, V>,
    compute: fn(&mut D, K) -> V,
) -> Result<V, Cycle<D::Frame>>
where
    D: QueryDb,
    K: Key,
    V: Clone,
{
    let running = match memo(db).slot(key) {
        Some(Slot::Done(value)) => return Ok(value.clone()),
        Some(Slot::Running) => true,
        None => false,
    };
    if running {
        db.runtime().cycles += 1;
        let active = db.runtime().active();
        let start = active.iter().position(|f| *f == frame).unwrap_or(0);
        let mut frames = active[start..].to_vec();
        frames.push(frame);
        return Err(Cycle { frames });
    }
    memo(db).set(key, Slot::Running);
    db.runtime().active.push(frame);
    let value = compute(db, key);
    db.runtime().active.pop();
    memo(db).set(key, Slot::Done(value.clone()));
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Frame {
        Fib(u64),
        Even(u64),
        Odd(u64),
    }

    #[derive(Default)]
    struct Db {
        runtime: Runtime<Frame>,
        fib: Memo<u64, u64>,
        even: Memo<u64, Result<bool, Vec<Frame>>>,
        odd: Memo<u64, Result<bool, Vec<Frame>>>,
        computed: u32,
    }

    impl QueryDb for Db {
        type Frame = Frame;

        fn runtime(&mut self) -> &mut Runtime<Frame> {
            &mut self.runtime
        }
    }

    fn fib(db: &mut Db, n: u64) -> u64 {
        execute(
            db,
            n,
            Frame::Fib(n),
            |db| &mut db.fib,
            |db, n| {
                db.computed += 1;
                if n < 2 { n } else { fib(db, n - 1) + fib(db, n - 2) }
            },
        )
        .expect("fib does not recurse on itself")
    }

    /// `even(n)` asks `odd(n)`, which asks `even(n)` again when `n` is zero,
    /// so it cycles exactly then.
    fn even(db: &mut Db, n: u64) -> Result<bool, Vec<Frame>> {
        execute(
            db,
            n,
            Frame::Even(n),
            |db| &mut db.even,
            |db, n| odd(db, n).map(|odd| !odd),
        )
        .unwrap_or_else(|cycle| Err(cycle.frames))
    }

    fn odd(db: &mut Db, n: u64) -> Result<bool, Vec<Frame>> {
        execute(
            db,
            n,
            Frame::Odd(n),
            |db| &mut db.odd,
            |db, n| {
                if n == 0 { even(db, n).map(|even| !even) } else { even(db, n - 1) }
            },
        )
        .unwrap_or_else(|cycle| Err(cycle.frames))
    }

    #[test]
    fn results_are_memoized() {
        let mut db = Db::default();
        assert_eq!(fib(&mut db, 50), 12_586_269_025);
        assert_eq!(db.computed, 51);
        assert_eq!(fib(&mut db, 50), 12_586_269_025);
        assert_eq!(db.computed, 51);
        assert_eq!(db.fib.peek(&10), Some(55));
        assert_eq!(db.fib.len(), 51);
        assert!(db.runtime.active().is_empty());
    }

    #[test]
    fn cycles_are_reported_with_their_path() {
        let mut db = Db::default();
        assert_eq!(
            even(&mut db, 0),
            Err(vec![Frame::Even(0), Frame::Odd(0), Frame::Even(0)])
        );
        assert!(db.runtime.active().is_empty());
        assert_eq!(
            even(&mut db, 2),
            Err(vec![Frame::Even(0), Frame::Odd(0), Frame::Even(0)])
        );
        assert!(db.even.peek(&0).is_some());
    }
}
