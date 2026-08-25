use core::ops::Range;

use crate::{
    Error, NativeFn,
    host::Syscode,
    instruction::{Instruction, Reg},
};

/// Function ID, local to a single module.
pub type FunctionId = u16;
/// Constant ID, local to a single module.
pub type ConstantId = u16;
/// Import slot, local to a single module's import table.
pub type ImportId = u16;
/// Identifies a module within the executing set (see [`ModuleResolver`]).
pub type ModuleId = u16;

#[derive(Debug, Clone, Copy)]
pub struct Import {
    pub module: ModuleId,
    pub function: FunctionId,
}

#[derive(Debug, Clone, Copy)]
pub enum FnType {
    Hxvm { entry_pc: usize },
    Host { syscode: Syscode },
    Native { ptr: NativeFn },
}

impl FnType {
    pub fn entry_pc(&self) -> Result<usize, Error> {
        match self {
            Self::Hxvm { entry_pc } => Ok(*entry_pc),
            _ => Err(Error::FunctionIsHost),
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Handler {
    pub start_pc: usize,
    pub end_pc: usize,
    pub entry_pc: usize,
    pub catch_reg: Reg,
    pub action: u8,
}

/// A function's handler table is a contiguous span of the program-wide
/// [`HandlerEntry`] table, addressed by index. Keeps [`Function`] `Copy`
/// and free of owned storage.
#[derive(Debug, Clone, Copy, Default)]
pub struct HandlerSpan {
    pub start: u32,
    pub end: u32,
}

impl HandlerSpan {
    #[inline(always)]
    fn into_range(self) -> Range<usize> {
        self.start as usize..self.end as usize
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Function {
    /// Function callable type
    pub ty: FnType,
    /// Number of arguments the function expects
    pub narg: Reg,
    /// Number of values the function returns
    pub nret: Reg,
    /// Number of registers the function uses
    pub nreg: Reg,
    /// Trap handlers, as a span into the program's handler table.
    pub handlers: HandlerSpan,
}

/// A borrowed, read-only view of a fully linked program.
///
/// Four independent slices sharing one lifetime. Point them at `&'static`
/// data (flash/ROM), stack/`static` arrays, or borrow from an owned
/// [`ProgramBuf`] (the `alloc` feature). `Copy` and zero-cost; pass it by
/// value into the interpreter so it lives in registers across the hot loop.
#[derive(Debug, Clone, Copy)]
pub struct Module<'m> {
    pub(crate) instructions: &'m [Instruction],
    pub(crate) functions: &'m [Function],
    pub(crate) handlers: &'m [Handler],
}

impl<'m> Module<'m> {
    pub fn new(instructions: &'m [Instruction], functions: &'m [Function], handlers: &'m [Handler]) -> Self {
        Self { instructions, functions, handlers }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.instructions.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.instructions.is_empty()
    }

    #[inline(always)]
    pub fn functions(&self) -> &'m [Function] {
        self.functions
    }

    #[inline(always)]
    pub fn instructions(&self) -> &'m [Instruction] {
        self.instructions
    }

    #[inline(always)]
    pub fn handlers(&self) -> &'m [Handler] {
        self.handlers
    }

    #[inline(always)]
    pub fn function(&self, id: FunctionId) -> &'m Function {
        &self.functions[id as usize]
    }

    #[inline(always)]
    pub fn instruction(&self, pc: usize) -> Instruction {
        self.instructions[pc]
    }

    /// Most-deeply-nested handler covering `pc` within `func`, if any.
    #[inline]
    pub fn handler_for(&self, func: FunctionId, pc: usize) -> Option<&'m Handler> {
        let span = self.function(func).handlers.into_range();
        let span = &self.handlers[span];
        // ranges are emitted nested, so the LAST matching entry is the most
        // deeply nested. Iterate reversed to catch the inner try.
        span.iter().rev().find(|h| h.start_pc <= pc && pc < h.end_pc)
    }
}
