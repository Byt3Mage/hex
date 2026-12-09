use crate::{FunctionId, ImportId, ModuleId, Opcode, Reg, SyscallId, Syscode, word};

#[derive(thiserror::Error, Copy, Clone, Debug)]
pub enum Trap {
    #[error("division by zero")]
    DivisionByZero,

    #[error("memory access out of bounds")]
    MemoryOOB,

    #[error("stack overflow")]
    StackOverflow,

    #[error("unreachable code reached")]
    Unreachable,

    /// Raised by host code, the runtime, a native or a syscall, with a
    /// code of its own; what it means is the host's to say.
    #[error("host trap with code {0}")]
    Host(u8),

    #[error("uncaught throw of {0}")]
    UncaughtThrow(word),
}

#[derive(thiserror::Error, Copy, Clone, Debug)]
pub enum Error {
    #[error("unknown opcode: {0}")]
    UnknownOp(Opcode),

    #[error("unknown syscode: {0}")]
    UnknownSys(Syscode),

    #[error("program counter out of bounds")]
    PcOOB,

    #[error("expected a bytecode function")]
    NotBytecode,

    #[error("argument count mismatch: expected {exp}, got {got}")]
    ArgcMismatch { exp: Reg, got: Reg },

    #[error("argument index '{index}' out of bounds (nargs: {narg})")]
    ArgOutOfBounds { index: Reg, narg: Reg },

    #[error("return value index '{index}' out of bounds (nret: {nret})")]
    RetOutOfBounds { index: Reg, nret: Reg },

    #[error("register file holds {have} registers; at least {need} are required")]
    RegisterFileTooSmall { have: usize, need: usize },

    #[error("module {0} is not in the module set")]
    InvalidModule(ModuleId),

    #[error("function {function} does not exist in module {module}")]
    InvalidFunction { module: ModuleId, function: FunctionId },

    #[error("import {import} of module {module} could not be resolved")]
    UnresolvedImport { module: ModuleId, import: ImportId },

    #[error("import {import} of module {module} does not match the signature of its export")]
    SignatureMismatch { module: ModuleId, import: ImportId },

    #[error("syscall {syscall} of module {module} is not one the host answers")]
    UnresolvedSyscall { module: ModuleId, syscall: SyscallId },

    #[error("syscall {syscall} of module {module} does not match the signature the host gives it")]
    SyscallMismatch { module: ModuleId, syscall: SyscallId },

    #[error("import target {function} in module {module} is itself an import")]
    ExternTarget { module: ModuleId, function: FunctionId },

    #[error("module {0} has the same name as an earlier module")]
    DuplicateModule(ModuleId),

    #[error("link table storage does not match the module set")]
    LinkStorage,

    #[error("data addresses do not match the module set, overlap, or overflow")]
    DataLayout,

    #[error("static data needs {need} bytes of memory; memory holds {have}")]
    DataOutOfMemory { need: usize, have: usize },
}
