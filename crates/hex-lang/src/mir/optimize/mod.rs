//! Optimizing the body the VM back end compiles, after inlining and
//! reference forwarding (`mir::inline`). Every step keeps what the body
//! does, traps included, so the interpreter, which runs bodies as
//! lowered, still agrees with the VM.
//!
//! The steps run in a fixed order, and the whole sequence repeats while
//! any of them changes the body, up to `ROUNDS` times:
//!
//! 1. `facts`: what is known about each stable local's value.
//! 2. `fold`: constants and copies forwarded, operations on constants
//!    computed, checks that cannot fail deleted, and branches on
//!    constants made jumps.
//! 3. `dead`: assignments nothing reads, with no effect, deleted.
//! 4. `simplify`: jumps to jumps threaded, straight chains of blocks
//!    joined, and blocks nothing reaches removed.
//!
//! Folding uses the same arithmetic as the interpreter
//! (`comptime::arith`), so a folded value is the value running the code
//! gives.
//!
//! - `scalar`: primitive values: how a type's bits are read and every
//!   value a type holds.

mod dead;
mod facts;
mod fold;
mod scalar;

#[cfg(test)]
mod tests;

use super::{body::Body, simplify};
use crate::db::Db;

/// The most times the steps repeat. Each round can only make constants
/// of more locals or remove more statements, so bodies settle in a few.
const ROUNDS: usize = 8;

/// Optimizes `body`.
pub fn run(db: &mut Db, body: &mut Body) {
    for _ in 0..ROUNDS {
        let facts = facts::Facts::of(db, body);
        let folded = fold::run(db, body, &facts);
        let removed = dead::run(db, body);
        if !(folded || removed) {
            return;
        }
        simplify::run(body);
    }
}
