//! What stops code that runs at compile time, with its messages.

use thiserror::Error;

/// Why an evaluation has no value, and what was computed when the reason is in
/// a function that it called.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
#[error("{why}{}", within.as_ref().map_or(String::new(), |within| format!(", while computing {within}")))]
pub struct EvalErrorKind {
    pub why: Why,
    pub within: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum Why {
    /// What a macro says is wrong.
    #[error("{0}")]
    Macro(String),
    #[error("a `quote` cannot put in a value of the type `{0}`")]
    NotPut(String),
    // Traps (spec 12.1).
    #[error("integer overflow")]
    Overflow,
    /// `core::slice::position` makes a negative index the largest `usize`.
    #[error(
        "the index is {}, and there are {len} elements",
        if *index == u64::MAX { "negative or too large".to_string() } else { index.to_string() }
    )]
    Index { index: u64, len: u64 },
    #[error(
        "{}, and there are {len} elements",
        if [*start, *end].contains(&u64::MAX) {
            "a bound of the range is negative or too large".to_string()
        } else {
            format!("the range is {start}..{end}")
        }
    )]
    Range { start: u64, end: u64, len: u64 },
    #[error("an index or a length is out of bounds")]
    Bounds,
    #[error("a `str` is cut inside a character")]
    CharBoundary,
    #[error("out of memory")]
    OutOfMemory,
    #[error("division by zero")]
    DivideByZero,
    #[error("panic: {0}")]
    Panic(String),

    // Limits (spec 12.5.2).
    #[error("this takes more than {0} steps to compute")]
    Steps(u64),
    #[error("this takes more than {0} calls inside one another")]
    Calls(usize),

    // What there is only at run time (spec 7.6.3, 10.18.9).
    #[error("an address is not known at compile time")]
    Address,
    #[error("which of two pointers into different blocks is lower is not known at compile time")]
    PointerOrder,
    #[error("`{0}` is not written in Hexlang, so it cannot be called at compile time")]
    Foreign(String),
    #[error("assembly does not run at compile time")]
    Assembly,
    #[error("this is only there in a shader")]
    OnlyInShader,
    #[error("what `{0}` holds changes at run time, so it cannot be used at compile time")]
    ChangingStatic(String),
    #[error("this value holds a pointer into a heap block that ends when it is computed; `ptr::make_static` keeps one")]
    HeapEnds,
    #[error("this value holds a pointer to a local, which ends when it is computed")]
    LocalEnds,
    #[error("`{0}` does not work at compile time yet")]
    NotYet(String),
    #[error("a type of {0} bytes is too large")]
    TooLarge(String),
    #[error("the value of {0} depends on itself")]
    Cycle(String),

    #[error("this makes no type: {0}")]
    NoType(String),
    #[error("`{name}` cannot take these arguments: {what}")]
    Refused { name: String, what: String },

    #[error("undefined behaviour: {0}")]
    Undefined(Undefined),
}

/// A condition of spec 10.21.15.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum Undefined {
    #[error("bytes {start} to {end} are used of a block that has {size}")]
    OutOfBlock { start: u64, end: u64, size: u64 },
    #[error("a pointer that points at nothing is used")]
    Dangling,
    #[error("a pointer to a local is used after the local ended")]
    EndedLocal,
    #[error("a pointer into a heap block is used after the block was freed")]
    Freed,
    #[error("a pointer that is not aligned to {0} is used")]
    Misaligned(u64),
    #[error("a pointer to what is no data is read or written")]
    NoData,
    #[error("static data is written to")]
    WritesStatic,
    #[error("a value is read where none was written")]
    NoValue,
    #[error("bytes of a pointer are read as a number")]
    PointerBytes,
    #[error("{found} is no value of `{ty}`")]
    Invalid { found: String, ty: String },
    #[error("a function is called through a pointer of another type")]
    WrongFunction,
    #[error("a heap block is freed or resized by what is no pointer to its start")]
    NotABlock,
    #[error("a heap block is freed or resized with another layout than it was made with")]
    WrongLayout,
    #[error("a heap block that was kept as static data is freed or resized")]
    KeptBlock,
    #[error("a pointer is moved out of its block")]
    LeavesBlock,
    #[error("the two ranges overlap")]
    Overlap,
    #[error("an unchecked operation fails its check")]
    Unchecked,
    #[error("code that is marked as never reached is reached")]
    Unreachable,
    #[error("what `assume` is given is false")]
    Assumed,
}

impl From<Undefined> for Why {
    fn from(what: Undefined) -> Why {
        Why::Undefined(what)
    }
}
