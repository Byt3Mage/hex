//! The hex back end: one package's MIR becomes one hex-vm module.
//!
//! `compile` finds what the package needs (`mir::mono`), then compiles
//! function by function from the package's exports, each function asking
//! for the ones it calls. What a package uses from elsewhere is compiled
//! into its own module, except for the functions a library or the runtime
//! supplies, and another user package's exports (`exports`). A
//! `#[native]` function is imported from the module `native` under its
//! declared name, and another package's export from that package's module.
//! A call of a `#[syscall]` function is a `SYSCALL` naming an entry of the
//! module's syscall table, which holds the declared name; as a function
//! value it is a small function that makes the syscall. Both are linked by
//! the function's path, such as `time::sleep`. The runtime's allocation and
//! write barriers are natives too, and its collection a syscall, which
//! `core` declares and the compiler calls (`Gen::core_fn`).
//!
//! Modules:
//!
//! - `asm`: instructions, labels and jumps.
//! - `module`: `ModuleBuf`, the module being built.
//! - `repr`: how a value is spread across registers.
//! - `abi`: how arguments and results are passed.
//! - `liveness`: live intervals and linear-scan register assignment.
//! - `frame`: where each local of a function lives.
//! - `data`: the data section: strings, constants, vtables and `TypeInfo`.
//! - `hash`: type ids and signature tags shared between modules.
//! - `emit`: one function's body.
//! - `helpers`: functions the compiler writes itself, such as allocation
//!   with a retry after collection, and the `List` and `String` operations.
//! - `tables`: operators, intrinsics and the runtime's functions, as rows.
//! - `errors`: the limits a function can exceed.
//! - `exports`: the functions a package exports, and their names.

pub mod abi;
pub mod asm;
pub mod data;
pub mod emit;
pub mod errors;
pub mod exports;
pub mod frame;
pub mod hash;
pub mod helpers;
pub mod liveness;
pub mod module;
pub mod repr;
pub mod tables;

#[cfg(test)]
mod library_type_tests;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, VecDeque};

use hex_vm::{FnType, Function, FunctionId, HandlerSpan, ImportId, SyscallId};

use self::{
    abi::Abi,
    data::StaticKey,
    errors::CodegenErrorKind,
    helpers::Helper,
    module::{ExportBuf, ImportBuf, ModuleBuf, SyscallBuf},
    repr::Reprs,
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    layout::shape::Shapes,
    mir::{
        InstanceId, Item,
        instance::{self, Instance},
        mono,
    },
    reflect::Reflection,
    resolve::{DefId, DefKind, PackageId},
    sema::{items, tables::attributes::ForeignKind, ty::List},
    source::FileId,
    syntax::span::Span,
};

/// A function of the module being built, by what it runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Callable {
    /// An instance's MIR body.
    Body(InstanceId),
    /// A closure body as a function value: it passes a null environment
    /// first, since only a closure without captures becomes one.
    Thunk(InstanceId),
    Helper(Helper),
    /// A `#[syscall]` function as a function value: it makes the syscall
    /// with the arguments it was called with.
    Syscall(InstanceId),
}

/// Compiles `package` into a module named after it. `shapes` is shared by
/// every package of a program, so shape ids agree across its modules.
pub fn compile(db: &mut Db, package: PackageId, shapes: &mut Shapes) -> Result<ModuleBuf, Vec<Diagnostic>> {
    let roots = mono::roots(db, package);
    let program = mono::collect(db, &roots);
    if !program.diagnostics.is_empty() {
        return Err(program.diagnostics);
    }
    let name = db.name(db.package(package).name).to_string();
    let mut g = Gen::new(db, shapes, package, name);
    for (def, name) in exports::exports(g.db, package) {
        let root = g.db.instances.intern(Instance {
            item: Item::Def(def),
            args: crate::sema::ty::List::EMPTY,
        });
        let function = g.function(root);
        let (params, ret) = instance::signature(g.db, root);
        let sig = hash::signature_tag(g.db, &params, ret);
        g.module.exports.push(ExportBuf { name, function, sig });
    }
    g.drain();
    match g.diagnostics.is_empty() {
        true => Ok(g.module),
        false => Err(g.diagnostics),
    }
}

/// The module being built, and everything shared by its functions.
pub struct Gen<'a> {
    pub db: &'a mut Db,
    pub shapes: &'a mut Shapes,
    pub reprs: Reprs,
    pub module: ModuleBuf,
    pub reflection: Reflection,
    package: PackageId,
    functions: HashMap<Callable, FunctionId>,
    imports: HashMap<(String, String), FunctionId>,
    /// The entry of the module's syscall table for each `#[syscall]`
    /// function called.
    syscalls: HashMap<DefId, SyscallId>,
    /// The export names of each other package whose exports were asked for.
    exports: HashMap<PackageId, HashMap<DefId, String>>,
    /// Functions given an id and still to be written.
    queue: VecDeque<(FunctionId, Callable)>,
    /// Static data already placed, by what it holds.
    pub placed: HashMap<StaticKey, u32>,
    pub diagnostics: Vec<Diagnostic>,
}

impl<'a> Gen<'a> {
    fn new(db: &'a mut Db, shapes: &'a mut Shapes, package: PackageId, name: String) -> Gen<'a> {
        Gen {
            db,
            shapes,
            reprs: Reprs::default(),
            module: ModuleBuf { name, ..ModuleBuf::default() },
            reflection: Reflection::default(),
            package,
            functions: HashMap::new(),
            imports: HashMap::new(),
            syscalls: HashMap::new(),
            exports: HashMap::new(),
            queue: VecDeque::new(),
            placed: HashMap::new(),
            diagnostics: Vec::new(),
        }
    }

    /// Writes every function given an id, including those the written ones
    /// ask for.
    fn drain(&mut self) {
        while let Some((id, callable)) = self.queue.pop_front() {
            match callable {
                Callable::Body(instance) => emit::function(self, id, instance),
                Callable::Thunk(instance) => helpers::thunk(self, id, instance),
                Callable::Helper(helper) => helpers::generate(self, id, helper),
                Callable::Syscall(instance) => helpers::syscall(self, id, instance),
            }
        }
    }

    /// How a call of the instance passes its arguments and result.
    pub fn abi(&mut self, id: InstanceId) -> Abi {
        let (params, ret) = instance::signature(self.db, id);
        Abi::new(self.db, &mut self.reprs, &params, ret)
    }

    /// The function that runs instance `id`: an import for a `#[native]`
    /// function or another package's export, a function making the syscall
    /// for a `#[syscall]` function, and otherwise its body, written into
    /// this module.
    pub fn function(&mut self, id: InstanceId) -> FunctionId {
        if let Some(&function) = self.functions.get(&Callable::Body(id)) {
            return function;
        }
        let abi = self.abi(id);
        if self.syscall_of(id).is_some() {
            let function = self.add(Callable::Syscall(id), &abi);
            self.functions.insert(Callable::Body(id), function);
            return function;
        }
        let instance = self.db.instances.get(id);
        let function = match self.import_of(&instance) {
            Some(import) => self.import(import, &abi),
            None => self.add(Callable::Body(id), &abi),
        };
        if !abi.fits() {
            let at = self.place_of(&instance);
            let function = instance::show(self.db, id);
            self.diagnostics
                .push(Diagnostic::codegen(at, CodegenErrorKind::TooManyWords { function }));
        }
        self.functions.insert(Callable::Body(id), function);
        function
    }

    /// The function value of a closure without captures.
    pub fn thunk(&mut self, closure: InstanceId) -> FunctionId {
        if let Some(&function) = self.functions.get(&Callable::Thunk(closure)) {
            return function;
        }
        let abi = self.abi(closure);
        // The thunk takes everything after the environment.
        let thunk_abi = Abi {
            params: abi.params[1..].to_vec(),
            ret: abi.ret,
            narg: abi.narg - 1,
            nret: abi.nret,
        };
        let function = self.add(Callable::Thunk(closure), &thunk_abi);
        self.functions.insert(Callable::Thunk(closure), function);
        function
    }

    /// The function the compiler writes for `helper`.
    pub fn helper(&mut self, helper: Helper) -> FunctionId {
        if let Some(&function) = self.functions.get(&Callable::Helper(helper)) {
            return function;
        }
        let (narg, nret) = helpers::words(helper);
        let abi = Abi {
            params: Vec::new(),
            ret: abi::Pass::Zero,
            narg,
            nret,
        };
        let function = self.add(Callable::Helper(helper), &abi);
        self.functions.insert(Callable::Helper(helper), function);
        function
    }

    /// The instance of the function `core` binds at its root as `name`,
    /// such as the runtime's `gc_alloc`, which the compiler calls itself.
    pub fn core_fn(&mut self, name: &str) -> InstanceId {
        let def = self
            .db
            .core_root(name)
            .expect("`core` binds the functions the compiler calls");
        self.db
            .instances
            .intern(Instance { item: Item::Def(def), args: List::EMPTY })
    }

    /// The entry of the module's syscall table that runs instance `id`, if
    /// it is a `#[syscall]` function, added on first use. The entry names
    /// the function's path and carries its signature tag and word counts.
    pub fn syscall_of(&mut self, id: InstanceId) -> Option<SyscallId> {
        let (kind, def) = mono::foreign(self.db, id)?;
        if kind != ForeignKind::Syscall {
            return None;
        }
        if let Some(&entry) = self.syscalls.get(&def) {
            return Some(entry);
        }
        let (params, ret) = instance::signature(self.db, id);
        let sig = hash::signature_tag(self.db, &params, ret);
        let abi = self.abi(id);
        let entry = SyscallId::try_from(self.module.syscalls.len()).expect("a module's syscalls fit a `SyscallId`");
        self.module.syscalls.push(SyscallBuf {
            name: items::path(self.db, def),
            sig,
            narg: abi.narg.min(255) as u8,
            nret: abi.nret.min(255) as u8,
        });
        self.syscalls.insert(def, entry);
        Some(entry)
    }

    /// Fills in a function's table entry once its code is written.
    pub fn define(&mut self, id: FunctionId, entry_pc: usize, nreg: u8) {
        let function = &mut self.module.functions[usize::from(id)];
        function.ty = FnType::Hxvm { entry_pc };
        function.nreg = nreg;
    }

    /// Where an instance is declared, for its diagnostics.
    pub fn place_of(&mut self, instance: &Instance) -> Option<(FileId, Span)> {
        let def = instance.owner()?;
        let data = self.db.def(def);
        Some((data.file, data.name_span))
    }

    /// Gives a new function an id and queues it to be written.
    fn add(&mut self, callable: Callable, abi: &Abi) -> FunctionId {
        let id = self.push_function(Function {
            ty: FnType::Hxvm { entry_pc: 0 },
            narg: abi.narg.min(255) as u8,
            nret: abi.nret.min(255) as u8,
            nreg: abi.narg.max(abi.nret).min(255) as u8,
            handlers: HandlerSpan::default(),
        });
        self.queue.push_back((id, callable));
        id
    }

    /// The function standing for `import`, added on first use.
    fn import(&mut self, import: ImportBuf, abi: &Abi) -> FunctionId {
        let key = (import.module.clone(), import.name.clone());
        if let Some(&function) = self.imports.get(&key) {
            return function;
        }
        let index = ImportId::try_from(self.module.imports.len()).expect("a module has at most 65536 imports");
        self.module.imports.push(import);
        let function = self.push_function(Function {
            ty: FnType::Extern { import: index },
            narg: abi.narg.min(255) as u8,
            nret: abi.nret.min(255) as u8,
            nreg: abi.narg.max(abi.nret).min(255) as u8,
            handlers: HandlerSpan::default(),
        });
        self.imports.insert(key, function);
        function
    }

    fn push_function(&mut self, function: Function) -> FunctionId {
        let id = FunctionId::try_from(self.module.functions.len()).expect("a module has at most 65536 functions");
        self.module.functions.push(function);
        id
    }

    /// The import that runs `instance`, if it is not compiled here.
    fn import_of(&mut self, instance: &Instance) -> Option<ImportBuf> {
        let Item::Def(def) = instance.item else { return None };
        if self.db.def(def).kind != DefKind::Fn {
            return None;
        }
        if let Some(kind) = self.db.fn_sig(def).attrs.foreign {
            debug_assert_eq!(kind, ForeignKind::Native, "a syscall is not imported");
            let (params, ret) = (self.db.fn_sig(def).params.clone(), self.db.fn_sig(def).ret);
            let sig = hash::signature_tag(self.db, &params, ret);
            return Some(ImportBuf {
                module: hex_runtime::library::NATIVE_MODULE.to_string(),
                name: items::path(self.db, def),
                sig,
            });
        }
        let package = self.db.def(def).package;
        let foreign = (package != self.package) && (package != self.db.core_package());
        if !foreign || !instance.args.is_empty() {
            return None;
        }
        let name = self.export_name(package, def)?;
        let module = self.db.name(self.db.package(package).name).to_string();
        let (params, ret) = (self.db.fn_sig(def).params.clone(), self.db.fn_sig(def).ret);
        let sig = hash::signature_tag(self.db, &params, ret);
        Some(ImportBuf { module, name, sig })
    }

    /// The name `package` exports `def` under, if it exports it.
    fn export_name(&mut self, package: PackageId, def: DefId) -> Option<String> {
        if !self.exports.contains_key(&package) {
            let names = exports::exports(self.db, package).into_iter().collect();
            self.exports.insert(package, names);
        }
        self.exports[&package].get(&def).cloned()
    }

    /// Reports that `instance`'s locals take more stack than a frame holds.
    pub fn frame_too_large(&mut self, instance: InstanceId) {
        let data = self.db.instances.get(instance);
        let at = self.place_of(&data);
        let function = instance::show(self.db, instance);
        self.diagnostics
            .push(Diagnostic::codegen(at, CodegenErrorKind::FrameTooLarge { function }));
    }

    /// Reports that the function being written needs more registers than
    /// the VM has.
    pub fn too_many_registers(&mut self, at: Option<(FileId, Span)>, function: String) {
        self.diagnostics
            .push(Diagnostic::codegen(at, CodegenErrorKind::TooManyRegisters { function }));
    }
}
