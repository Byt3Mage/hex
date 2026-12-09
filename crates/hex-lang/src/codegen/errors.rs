//! The errors code generation reports: limits of the VM that a function
//! or a module exceeds. Each is reported at the definition it concerns.
//!
//! # How to add an error
//!
//! Add a variant with its `#[error(...)]` message here, and report it from
//! the part of `codegen` that finds it.

use thiserror::Error;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CodegenErrorKind {
    #[error("`{function}` needs more than 255 registers; split it into smaller functions")]
    TooManyRegisters { function: String },
    #[error(
        "this package allocates more than {limit} kinds of heap object, which is more than one compiled unit can describe"
    )]
    TooManyShapes { limit: usize },
    #[error("`{function}` takes or returns more than 255 words; pass large values by reference")]
    TooManyWords { function: String },
    #[error("`{function}` holds more than 4 GiB of values on the stack; keep large values on the heap, as in a `List`")]
    FrameTooLarge { function: String },
}
