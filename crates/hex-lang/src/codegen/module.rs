//! `ModuleBuf`, the owned form of a hex-vm module: what codegen builds,
//! and what the embedder verifies and links. The VM's `RawModule` borrows
//! everything, so `tables` and `raw` lend a `ModuleBuf` out as one.

use hex_vm::{Export, Function, FunctionId, Import, Instruction, RawModule, Relocation};

#[derive(Clone, Debug)]
pub struct ImportBuf {
    pub module: String,
    pub name: String,
    pub sig: u64,
}

#[derive(Clone, Debug)]
pub struct ExportBuf {
    pub name: String,
    pub function: FunctionId,
    pub sig: u64,
}

#[derive(Debug)]
pub struct Table<'p> {
    pub imports: Box<[Import<'p>]>,
    pub exports: Box<[Export<'p>]>,
}

#[derive(Clone, Debug, Default)]
pub struct ModuleBuf {
    pub name: String,
    pub instructions: Vec<Instruction>,
    pub functions: Vec<Function>,
    pub imports: Vec<ImportBuf>,
    pub exports: Vec<ExportBuf>,
    pub data: Vec<u8>,
    pub relocations: Vec<Relocation>,
}

impl ModuleBuf {
    /// The import and export table as the VM's borrowed types, for `raw`.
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

        Table { imports, exports }
    }

    /// The module as the VM's `RawModule`, with tables from `tables`.
    pub fn raw<'a>(&'a self, imports: &'a [Import<'a>], exports: &'a [Export<'a>]) -> RawModule<'a> {
        RawModule {
            name: &self.name,
            instructions: &self.instructions,
            functions: &self.functions,
            handlers: &[],
            imports,
            exports,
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
