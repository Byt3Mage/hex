//! Room on the stack for recursion as deep as a program's nesting. Each
//! pass walks the tree recursively, and a well-formed program may nest
//! without limit (spec 1.2): a sum of thousands of terms is a tree
//! thousands deep. So each pass runs its recursive entry points through
//! `deep`, which grows the stack onto the heap when little is left, as
//! the comptime machine does for every call it nests. A recursive walk
//! over the tree that skips `deep` can still overflow; the deep-nesting
//! tests in `driver::tests` compile programs deep enough to find one.

/// The stack left below which `deep` grows it.
const RED_ZONE: usize = 256 << 10;

/// How much `deep` grows the stack by.
const GROWTH: usize = 4 << 20;

/// Runs `f`, on a newly grown stack when the current one is low.
#[inline]
pub fn deep<R>(f: impl FnOnce() -> R) -> R {
    stacker::maybe_grow(RED_ZONE, GROWTH, f)
}
