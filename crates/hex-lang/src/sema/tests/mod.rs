//! Tests of `sema`, one file per part of it:
//!
//! - `body`: body checking: inferred types and the errors in bodies.
//! - `checking`: calls with comptime arguments, coercions, and patterns,
//!   in cases that once crashed, miscompiled, or were wrongly rejected.
//! - `conversions`: implicit coercions and `as` casts.
//! - `items`: item signatures, members, and associated items.
//! - `limits`: values in types, sizes, and the limits of spec 12.8.
//! - `thir`: the typed tree the checker builds, read as text.
//! - `traits`: trait solving, `Copy`, associated types, and impl checks.

mod body;
mod checking;
mod conversions;
mod items;
mod limits;
mod thir;
mod traits;
