//! The language traps: the runtime checks the compiler emits, each with
//! the reserved code it raises with `THROW`, so the host can tell which
//! check failed. Traps the VM detects by itself (an out-of-bounds memory
//! access, division by zero and running out of call frames) stay VM traps
//! and are not listed here; `StackOverflow` is the shadow stack, which
//! compiled code checks itself.
//!
//! # How to add a trap
//!
//! Add a variant to `Trap`, an arm to `row` with its code, the name
//! MIR text uses for it, and the message a host can show for it. Codes are
//! part of the contract with hosts: never reuse or renumber one.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Trap {
    /// Integer arithmetic left its type's range.
    Overflow,
    /// `opt!` on `null`.
    NullUnwrap,
    /// An index or range outside an array, slice or `List`.
    OutOfBounds,
    /// A `str` sliced or truncated off a character boundary.
    CharBoundary,
    /// An allocation failed again after a full collection.
    OutOfMemory,
    /// A function's frame does not fit what is left of the shadow stack.
    StackOverflow,
    /// A map indexed with a key it does not hold.
    MissingKey,
}

/// Every trap, for looking one up by its code.
pub const ALL: [Trap; 7] = [
    Trap::Overflow,
    Trap::NullUnwrap,
    Trap::OutOfBounds,
    Trap::CharBoundary,
    Trap::OutOfMemory,
    Trap::StackOverflow,
    Trap::MissingKey,
];

impl Trap {
    /// The code the trap raises.
    pub fn code(self) -> u8 {
        row(self).0
    }

    /// The trap that raises `code`, if any.
    pub fn from_code(code: u64) -> Option<Trap> {
        ALL.into_iter().find(|trap| u64::from(trap.code()) == code)
    }

    /// The trap's name in MIR text.
    pub fn name(self) -> &'static str {
        row(self).1
    }

    /// What went wrong, for a host to show.
    pub fn message(self) -> &'static str {
        row(self).2
    }
}

/// The trap's code, its name in MIR text, and its message. Every trap is
/// listed, so a new one cannot be added without them.
#[rustfmt::skip]
fn row(trap: Trap) -> (u8, &'static str, &'static str) {
    match trap {
        Trap::Overflow => (1, "overflow", "integer arithmetic overflowed"),
        Trap::NullUnwrap => (2, "null_unwrap", "`!` unwrapped `null`"),
        Trap::OutOfBounds => (3, "out_of_bounds", "an index or range was out of bounds"),
        Trap::CharBoundary => (4, "char_boundary", "a `str` was cut inside a character"),
        Trap::OutOfMemory => (5, "out_of_memory", "memory ran out"),
        Trap::StackOverflow => (6, "stack_overflow", "the stack overflowed"),
        Trap::MissingKey => (7, "missing_key", "a map was indexed with a key it does not hold"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn codes_and_names_are_unique() {
        for (i, trap) in ALL.iter().enumerate() {
            assert_eq!(Trap::from_code(u64::from(trap.code())), Some(*trap));
            for other in &ALL[(i + 1)..] {
                assert_ne!(trap, other);
                assert_ne!(trap.code(), other.code());
                assert_ne!(trap.name(), other.name());
            }
        }
        assert_eq!(Trap::OutOfBounds.code(), 3);
        assert_eq!(Trap::NullUnwrap.name(), "null_unwrap");
    }
}
