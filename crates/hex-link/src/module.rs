//! `ModuleBuf`, a hex-vm module in owned form: what a compiler builds into
//! a unit, and what the linker lends to the VM. The VM's `RawModule`
//! borrows everything, so `tables` and `raw` lend a `ModuleBuf` out as one.

use alloc::{boxed::Box, string::String, vec::Vec};

use hex_vm::{Export, Function, FunctionId, Import, Instruction, RawModule, Relocation, Syscall};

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

/// A module's import, export and syscall tables as the VM's borrowed types.
#[derive(Debug)]
pub struct Table<'m> {
    pub imports: Box<[Import<'m>]>,
    pub exports: Box<[Export<'m>]>,
    pub syscalls: Box<[Syscall<'m>]>,
}

#[derive(Clone, Debug, Default)]
pub struct ModuleBuf {
    pub name: String,
    pub instructions: Vec<Instruction>,
    pub functions: Vec<Function>,
    pub imports: Vec<ImportBuf>,
    pub exports: Vec<ExportBuf>,
    pub syscalls: Vec<SyscallBuf>,
    pub data: Vec<u8>,
    pub relocations: Vec<Relocation>,
}

impl ModuleBuf {
    /// The import, export and syscall tables as the VM's borrowed types,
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

        Table { imports, exports, syscalls }
    }

    /// The module as the VM's `RawModule`, with tables from `tables`.
    pub fn raw<'a>(&'a self, table: &'a Table<'a>) -> RawModule<'a> {
        RawModule {
            name: &self.name,
            instructions: &self.instructions,
            functions: &self.functions,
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
