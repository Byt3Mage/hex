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
    #[error(
        "`{function}` calls a function value that takes or returns more than 255 words; pass large values by reference"
    )]
    CallsTooManyWords { function: String },
    #[error("this package's module needs more than {limit}, more than one compiled unit holds")]
    ModuleTooLarge { limit: Limit },
}

/// A table of a compiled module whose size the VM bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// Functions, imports included: a function id is 16 bits.
    Functions,
    /// Imports: an import id is 16 bits.
    Imports,
    /// Syscall table entries: a syscall id is 16 bits.
    Syscalls,
    /// Instructions: a `JMP` names its target, at most the code's end, in
    /// 24 bits.
    Code,
    /// Bytes of static data: a data offset is 32 bits.
    Data,
}

impl Limit {
    /// The largest size the table may have.
    pub const fn max(self) -> u64 {
        match self {
            Limit::Functions | Limit::Imports | Limit::Syscalls => 1 << 16,
            Limit::Code => (1 << 24) - 1,
            Limit::Data => u32::MAX as u64,
        }
    }
}

impl std::fmt::Display for Limit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Limit::Functions => "65,536 functions",
            Limit::Imports => "65,536 imports",
            Limit::Syscalls => "65,536 syscalls",
            Limit::Code => "16,777,215 instructions",
            Limit::Data => "4 GiB of static data",
        })
    }
}
