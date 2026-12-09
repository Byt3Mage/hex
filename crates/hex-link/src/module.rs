//! `ModuleBuf`, a hex-vm module in owned form: what a compiler builds into
//! a unit, and what the linker lends to the VM. The VM's `RawModule`
//! borrows everything, so `tables` and `raw` lend a `ModuleBuf` out as one.

use alloc::{boxed::Box, string::String, vec::Vec};

use hex_vm::{
    Export, FnType, Function, FunctionId, HandlerSpan, Import, ImportId, Instruction, RawModule, Relocation, Syscall,
};

/// A function the module imports: the export `name` of the module
/// `module`, with signature tag `sig`.
#[derive(Clone, Debug)]
pub struct ImportBuf {
    pub module: String,
    pub name: String,
    pub sig: u64,
}

/// A syscall the module makes: its path, signature tag and word counts,
/// resolved to a syscode at link time.
#[derive(Clone, Debug)]
pub struct SyscallBuf {
    pub name: String,
    pub sig: u64,
    pub narg: u8,
    pub nret: u8,
}

/// A function the module exports under `name`, with signature tag `sig`.
#[derive(Clone, Debug)]
pub struct ExportBuf {
    pub name: String,
    pub function: FunctionId,
    pub sig: u64,
}

/// What a function of a unit runs: the module's own bytecode, or one of
/// its imports. A unit holds no native function; only the host's module of
/// natives does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnKind {
    /// The module's code from instruction `entry_pc`.
    Bytecode { entry_pc: usize },
    /// The module's import `import`.
    Import { import: ImportId },
}

/// A function of a unit's module: what it runs, and its register counts.
/// A unit's module has no handler table, so its functions have no
/// handlers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FunctionBuf {
    pub kind: FnKind,
    pub narg: u8,
    pub nret: u8,
    pub nreg: u8,
}

impl FunctionBuf {
    /// The function as the VM's type.
    pub fn function(&self) -> Function {
        let ty = match self.kind {
            FnKind::Bytecode { entry_pc } => FnType::Hxvm { entry_pc },
            FnKind::Import { import } => FnType::Extern { import },
        };
        Function {
            ty,
            narg: self.narg,
            nret: self.nret,
            nreg: self.nreg,
            handlers: HandlerSpan::default(),
        }
    }
}

/// A module's function, import, export and syscall tables as the VM's
/// types.
#[derive(Debug)]
pub struct Table<'m> {
    pub functions: Box<[Function]>,
    pub imports: Box<[Import<'m>]>,
    pub exports: Box<[Export<'m>]>,
    pub syscalls: Box<[Syscall<'m>]>,
}

#[derive(Clone, Debug, Default)]
pub struct ModuleBuf {
    pub name: String,
    pub instructions: Vec<Instruction>,
    pub functions: Vec<FunctionBuf>,
    pub imports: Vec<ImportBuf>,
    pub exports: Vec<ExportBuf>,
    pub syscalls: Vec<SyscallBuf>,
    pub data: Vec<u8>,
    pub relocations: Vec<Relocation>,
}

impl ModuleBuf {
    /// The function, import, export and syscall tables as the VM's types,
    /// for `raw`.
    pub fn tables(&self) -> Table<'_> {
        let imports = self
            .imports
            .iter()
            .map(|import| Import {
                module: &import.module,
                name: &import.name,
                sig: import.sig,
            })
            .collect();

        let exports = self
            .exports
            .iter()
            .map(|export| Export {
                name: &export.name,
                func: export.function,
                sig: export.sig,
            })
            .collect();

        let syscalls = self
            .syscalls
            .iter()
            .map(|syscall| Syscall {
                name: &syscall.name,
                sig: syscall.sig,
                narg: syscall.narg,
                nret: syscall.nret,
            })
            .collect();

        let functions = self.functions.iter().map(FunctionBuf::function).collect();
        Table { functions, imports, exports, syscalls }
    }

    /// The module as the VM's `RawModule`, with tables from `tables`.
    pub fn raw<'a>(&'a self, table: &'a Table<'a>) -> RawModule<'a> {
        RawModule {
            name: &self.name,
            instructions: &self.instructions,
            functions: &table.functions,
            handlers: &[],
            imports: &table.imports,
            exports: &table.exports,
            syscalls: &table.syscalls,
            data: &self.data,
            relocations: &self.relocations,
        }
    }

    /// The export named `name`, if any.
    pub fn export(&self, name: &str) -> Option<FunctionId> {
        self.exports
            .iter()
            .find(|export| export.name == name)
            .map(|export| export.function)
    }
}
