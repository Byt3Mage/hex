//! The language traps: the runtime checks the compiler emits, each with
//! the reserved code it raises with `THROW`, so the host can tell which
//! check failed. Traps the VM detects by itself (an out-of-bounds memory
//! access, division by zero and running out of call frames) stay VM traps
//! and are not listed here; `StackOverflow` is the shadow stack, which
//! compiled code checks itself.
//!
//! # How to add a trap
//!
//! Add a variant to `Trap` and a row to `TRAPS` with its code and the name
//! MIR text uses for it. Codes are part of the contract with hosts: never
//! reuse or renumber one.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Trap {
    /// Integer arithmetic left its type's range.
    Overflow,
    /// `opt!` on `null`.
    NullUnwrap,
    /// An index or range outside an array, slice or `vec`.
    OutOfBounds,
    /// A `str` sliced or truncated off a character boundary.
    CharBoundary,
    /// An allocation failed again after a full collection.
    OutOfMemory,
    /// A function's frame does not fit what is left of the shadow stack.
    StackOverflow,
}

#[rustfmt::skip]
const TRAPS: &[(Trap, u8, &str)] = &[
    // trap               code  name in MIR text
    (Trap::Overflow,      1,    "overflow"),
    (Trap::NullUnwrap,    2,    "null_unwrap"),
    (Trap::OutOfBounds,   3,    "out_of_bounds"),
    (Trap::CharBoundary,  4,    "char_boundary"),
    (Trap::OutOfMemory,   5,    "out_of_memory"),
    (Trap::StackOverflow, 6,    "stack_overflow"),
];

impl Trap {
    /// The code the trap raises.
    pub fn code(self) -> u8 {
        row(self).1
    }

    /// The trap that raises `code`, if any.
    pub fn from_code(code: u64) -> Option<Trap> {
        TRAPS.iter().find(|row| u64::from(row.1) == code).map(|row| row.0)
    }

    /// The trap's name in MIR text.
    pub fn name(self) -> &'static str {
        row(self).2
    }
}

fn row(trap: Trap) -> &'static (Trap, u8, &'static str) {
    TRAPS
        .iter()
        .find(|row| row.0 == trap)
        .expect("every trap has a row in TRAPS")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn codes_and_names_are_unique() {
        for (i, (trap, code, name)) in TRAPS.iter().enumerate() {
            for (other, other_code, other_name) in &TRAPS[(i + 1)..] {
                assert_ne!(trap, other);
                assert_ne!(code, other_code);
                assert_ne!(name, other_name);
            }
        }
        assert_eq!(Trap::OutOfBounds.code(), 3);
        assert_eq!(Trap::NullUnwrap.name(), "null_unwrap");
    }
}
