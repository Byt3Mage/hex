//! The hex back end: one package's MIR becomes one hex-vm module, in a
//! `hex_link::Unit` with the shapes its code allocates with.
//!
//! `compile` finds what the package needs (`mir::mono`), then compiles
//! function by function from the package's exports, each function asking
//! for the ones it calls. What a package uses from elsewhere is compiled
//! into its own module, except for the functions a library or the runtime
//! supplies, and another user package's exports (`exports`). A
//! `#[native]` function is imported from the module of natives
//! (`hex_link::NATIVE`) under its path, and another package's export from
//! that package's module.
//! A call of a `#[syscall]` function is a `SYSCALL` naming an entry of the
//! module's syscall table, which holds the declared name; as a function
//! value it is a small function that makes the syscall. Both are linked by
//! the function's path, such as `time::sleep`. The runtime's allocation and
//! write barriers are natives too, and its collection a syscall, which
//! `core` declares and the compiler calls (`Gen::core_fn`).
//!
//! A unit's shapes are its own: the package's code numbers them from 0, as
//! `Shapes` interns them, and the linker merges every unit's into one
//! table, rewriting each shape id the code loads (`asm::Asm::shape`).
//!
//! Modules:
//!
//! - `asm`: instructions, labels, jumps and shape loads.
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
#[cfg(feature = "fuzz")]
pub mod probe;
pub mod repr;
pub mod tables;

#[cfg(test)]
mod tests;

use std::collections::VecDeque;

use crate::fx::{HashMap, HashSet};

use hex_link::{ExportBuf, FnKind, FunctionBuf, ImportBuf, ModuleBuf, NATIVE, SyscallBuf, Unit};
use hex_vm::{FunctionId, SyscallId};

use self::{
    abi::{Abi, TooManyWords},
    asm::{Asm, AsmError},
    data::StaticKey,
    emit::Malformed,
    errors::{CodegenErrorKind, Limit},
    helpers::Helper,
    repr::Reprs,
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    layout::shape::{SHAPE_LIMIT, ShapeId, Shapes, TooManyShapes},
    mir::{
        InstanceId, Item,
        instance::{self, Instance},
        mono,
    },
    reflect::Reflection,
    resolve::{DefId, DefKind, PackageId},
    sema::{items, tables::attributes::ForeignKind, ty::TyId},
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

/// Compiles `package` into a unit whose module is named after it.
pub fn compile(db: &mut Db, package: PackageId) -> Result<Unit, Vec<Diagnostic>> {
    let roots = mono::roots(db, package);
    let program = mono::collect(db, &roots);
    if !program.diagnostics.is_empty() {
        return Err(program.diagnostics);
    }
    let name = db.name(db.package(package).name).to_string();
    let mut g = Gen::new(db, package, name);
    for (def, name) in exports::exports(g.db, package) {
        let root = g.db.instances.intern(Instance::plain(def));
        let function = g.function(root);
        let (params, ret) = instance::signature(g.db, root);
        let sig = g.signature_tag(&params, ret);
        g.module.exports.push(ExportBuf { name, function, sig });
    }
    g.drain();
    if !g.diagnostics.is_empty() {
        return Err(g.diagnostics);
    }
    // Code generation may compute constants and type functions for the
    // first time; anything reported while it ran stops the compile.
    if !g.db.reported().is_empty() {
        return Err(g.db.reported().to_vec());
    }
    let resources = resources(g.db, package);
    let mut type_ids: Vec<(u64, String)> = g.type_ids.into_values().collect();
    type_ids.sort();
    Ok(Unit {
        module: g.module,
        shapes: g.shapes.into_list(),
        shape_sites: g.shape_sites,
        resources,
        type_ids,
    })
}

/// The path of every `#[resource]` struct `package` declares.
fn resources(db: &mut Db, package: PackageId) -> Vec<String> {
    let defs = db.package_items(package).defs.clone();
    let mut out = Vec::new();
    for def in defs {
        if (db.def(def).kind == DefKind::Struct) && db.adt(def).attrs.resource {
            out.push(items::path(db, def));
        }
    }
    out
}

/// The module being built, and everything shared by its functions.
pub struct Gen<'a> {
    pub db: &'a mut Db,
    /// The shapes the unit's code allocates with, by the unit's own ids.
    pub shapes: Shapes,
    pub reprs: Reprs,
    pub module: ModuleBuf,
    /// The module address of each shape id the code loads.
    shape_sites: Vec<u32>,
    /// The type id of each type the code names one for, with its ABI name.
    type_ids: HashMap<TyId, (u64, String)>,
    pub reflection: Reflection,
    package: PackageId,
    functions: HashMap<Callable, FunctionId>,
    imports: HashMap<(String, String), FunctionId>,
    /// The entry of the module's syscall table for each `#[syscall]`
    /// function called.
    syscalls: HashMap<DefId, SyscallId>,
    /// Instances whose signature passes the call window, reported once.
    too_many_words: HashSet<InstanceId>,
    /// The export names of each other package whose exports were asked for.
    exports: HashMap<PackageId, HashMap<DefId, String>>,
    /// Functions given an id and still to be written.
    queue: VecDeque<(FunctionId, Callable)>,
    /// Static data already placed, by what it holds.
    pub placed: HashMap<StaticKey, u32>,
    pub diagnostics: Vec<Diagnostic>,
}

impl<'a> Gen<'a> {
    fn new(db: &'a mut Db, package: PackageId, name: String) -> Gen<'a> {
        Gen {
            db,
            shapes: Shapes::default(),
            reprs: Reprs::default(),
            module: ModuleBuf { name, ..ModuleBuf::default() },
            shape_sites: Vec::new(),
            type_ids: HashMap::default(),
            reflection: Reflection::default(),
            package,
            functions: HashMap::default(),
            imports: HashMap::default(),
            syscalls: HashMap::default(),
            too_many_words: HashSet::default(),
            exports: HashMap::default(),
            queue: VecDeque::new(),
            placed: HashMap::default(),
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

    /// How a call of the instance passes its arguments and result, or
    /// `None` when they take more registers than a call window passes,
    /// which is reported once, at the instance's definition.
    pub fn abi(&mut self, id: InstanceId) -> Option<Abi> {
        let (params, ret) = instance::signature(self.db, id);
        match Abi::new(self.db, &mut self.reprs, &params, ret) {
            Ok(abi) => Some(abi),
            Err(TooManyWords) => {
                if self.too_many_words.insert(id) {
                    let instance = self.db.instances.get(id);
                    let at = self.place_of(&instance);
                    let function = instance::show(self.db, id);
                    self.diagnostics
                        .push(Diagnostic::codegen(at, CodegenErrorKind::TooManyWords { function }));
                }
                None
            }
        }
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
        let function = match self.syscall_of(id) {
            Some(_) => self.add(Callable::Syscall(id), abi.as_ref()),
            None => {
                let instance = self.db.instances.get(id);
                match self.import_of(&instance) {
                    Some(import) => self.import(import, abi.as_ref()),
                    None => self.add(Callable::Body(id), abi.as_ref()),
                }
            }
        };
        self.functions.insert(Callable::Body(id), function);
        function
    }

    /// The function value of a closure without captures.
    pub fn thunk(&mut self, closure: InstanceId) -> FunctionId {
        if let Some(&function) = self.functions.get(&Callable::Thunk(closure)) {
            return function;
        }
        // The thunk takes everything after the environment.
        let thunk_abi = self.abi(closure).and_then(|abi| self.thunk_abi(&abi));
        let function = self.add(Callable::Thunk(closure), thunk_abi.as_ref());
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
        let function = self.add(Callable::Helper(helper), Some(&abi));
        self.functions.insert(Callable::Helper(helper), function);
        function
    }

    /// The instance of the function `def` of `core`, such as the
    /// runtime's `gc_alloc`, which the compiler calls itself (see `lang`).
    pub fn core_fn(&mut self, def: DefId) -> InstanceId {
        self.db.instances.intern(Instance::plain(def))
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
        let sig = self.signature_tag(&params, ret);
        // Past the limit the module is reported and discarded, and entry 0
        // stands in for the rest.
        let entry = self.count(Limit::Syscalls, self.module.syscalls.len()).unwrap_or(0);
        // A signature past the window is reported by `abi`, and the module
        // discarded.
        let (narg, nret) = self.abi(id).map_or((0, 0), |abi| (abi.narg, abi.nret));
        self.module
            .syscalls
            .push(SyscallBuf { name: items::path(self.db, def), sig, narg, nret });
        self.syscalls.insert(def, entry);
        Some(entry)
    }

    /// The type id of `ty`, noted with its ABI name for the unit's table.
    /// A type id is made for the types of instance bodies, which are
    /// monomorphic (`hash`); one that is not is kept as an internal error,
    /// which stops the compile, and 0 stands in.
    pub fn type_id(&mut self, ty: TyId) -> u64 {
        if let Some(&(id, _)) = self.type_ids.get(&ty) {
            return id;
        }
        match hash::type_id(self.db, ty).and_then(|id| Ok((id, hash::abi_name(self.db, ty)?))) {
            Ok((id, name)) => {
                self.type_ids.insert(ty, (id, name));
                id
            }
            Err(Malformed(what)) => {
                self.internal_error(what);
                0
            }
        }
    }

    /// The signature tag of a function taking `params` and giving `ret`:
    /// an instance's or a non-generic function's signature, which is
    /// monomorphic (`hash`). One that is not is kept as an internal error,
    /// which stops the compile, and 0 stands in.
    pub fn signature_tag(&mut self, params: &[TyId], ret: TyId) -> u64 {
        hash::signature_tag(self.db, params, ret).unwrap_or_else(|Malformed(what)| {
            self.internal_error(what);
            0
        })
    }

    /// The module address the next function's code starts at. Code past
    /// the module's limit is never added (`append`), so it fits.
    pub fn code_end(&self) -> u32 {
        u32::try_from(self.module.instructions.len()).unwrap_or(u32::MAX)
    }

    /// Adds a finished function's code to the module's. Code past the
    /// module's limit is reported once and dropped, and so is code with an
    /// unbound label, an internal error: each label's `Pending` is bound
    /// by the code that made it, and every block's, trap's and the exit's
    /// by `emit::function`.
    pub fn append(&mut self, asm: Asm) {
        match asm.finish() {
            Ok(assembled) => {
                self.module.instructions.extend(assembled.code);
                self.shape_sites.extend(assembled.shape_sites);
            }
            Err(AsmError::TooLarge) => self.module_too_large(Limit::Code),
            Err(AsmError::Unbound) => self.internal_error("generated code jumps to a label it never binds"),
        }
    }

    /// Writes function `id` as one instruction that stops, for a function
    /// whose code is not written because of an error already reported,
    /// which discards the module.
    pub fn placeholder(&mut self, id: FunctionId) {
        let start = self.code_end();
        let mut asm = Asm::new(start);
        asm.op(hex_vm::unreachable());
        self.append(asm);
        self.define(id, start, 0);
    }

    /// Fills in function `id`'s table entry once its code, from module
    /// address `entry_pc`, is written.
    pub fn define(&mut self, id: FunctionId, entry_pc: u32, nreg: u8) {
        if let Some(function) = self.module.functions.get_mut(usize::from(id)) {
            function.kind = FnKind::Bytecode { entry_pc: entry_pc as usize };
            function.nreg = nreg;
        }
    }

    /// Where an instance is declared, for its diagnostics.
    pub fn place_of(&mut self, instance: &Instance) -> Option<(FileId, Span)> {
        let def = instance.owner()?;
        let data = self.db.def(def);
        Some((data.file, data.name_span))
    }

    /// Gives a new function an id and queues it to be written. Without an
    /// ABI, one past the call window that is reported already, its table
    /// entry takes no registers; the module is discarded.
    fn add(&mut self, callable: Callable, abi: Option<&Abi>) -> FunctionId {
        let id = self.push_function(entry(FnKind::Bytecode { entry_pc: 0 }, abi));
        self.queue.push_back((id, callable));
        id
    }

    /// The function standing for `import`, added on first use.
    fn import(&mut self, import: ImportBuf, abi: Option<&Abi>) -> FunctionId {
        let key = (import.module.clone(), import.name.clone());
        if let Some(&function) = self.imports.get(&key) {
            return function;
        }
        // Past the limit the module is reported and discarded, and import 0
        // stands in for the rest.
        let index = self.count(Limit::Imports, self.module.imports.len()).unwrap_or(0);
        self.module.imports.push(import);
        let function = self.push_function(entry(FnKind::Import { import: index }, abi));
        self.imports.insert(key, function);
        function
    }

    /// Adds `function` to the module's table. Past the limit the module is
    /// reported and discarded, and function 0 stands in for the rest.
    fn push_function(&mut self, function: FunctionBuf) -> FunctionId {
        let id = self.count(Limit::Functions, self.module.functions.len()).unwrap_or(0);
        self.module.functions.push(function);
        id
    }

    /// The id the next item of a table limited by `limit` takes, its
    /// current length, or `None`, reported once, when the table is full.
    fn count<Id: TryFrom<usize>>(&mut self, limit: Limit, len: usize) -> Option<Id> {
        match Id::try_from(len) {
            Ok(id) => Some(id),
            Err(_) => {
                self.module_too_large(limit);
                None
            }
        }
    }

    /// Reports, once, that the module passes `limit`.
    pub fn module_too_large(&mut self, limit: Limit) {
        let error = Diagnostic::codegen(None, CodegenErrorKind::ModuleTooLarge { limit });
        if !self.diagnostics.contains(&error) {
            self.diagnostics.push(error);
        }
    }

    /// The thunk's ABI: the closure's without the environment, which the
    /// thunk passes itself.
    fn thunk_abi(&mut self, closure: &Abi) -> Option<Abi> {
        let abi = closure.without_environment();
        if abi.is_none() {
            // A closure body's first parameter is a reference to the
            // closure (`instance::closure_signature`), and a reference to
            // a sized type is one register.
            self.internal_error("a closure body's first parameter is not one register");
        }
        abi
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
            let sig = self.signature_tag(&params, ret);
            return Some(ImportBuf {
                module: NATIVE.to_string(),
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
        let sig = self.signature_tag(&params, ret);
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

    /// Keeps an internal error with the database (`Db::internal_error`):
    /// a state code generation believes cannot happen. The compile stops
    /// with it, so nothing is written for the code that met it.
    pub fn internal_error(&mut self, what: &'static str) {
        let _ = self.db.internal_error(Diagnostic::internal(None, what));
    }

    /// The shape of `@alloc`'s object for `ty` (`array: false`), or of a
    /// buffer of `ty` elements (`array: true`). When the unit's table is
    /// full, that is reported once, the unit is not written, and the leaf
    /// shape stands in for the code that follows, which is never used.
    pub fn shape(&mut self, ty: TyId, array: bool) -> ShapeId {
        let found = match array {
            false => self.shapes.of(self.db, ty),
            true => self.shapes.array_of(self.db, ty),
        };
        match found {
            Ok(id) => id,
            Err(TooManyShapes) => {
                let error = Diagnostic::codegen(None, CodegenErrorKind::TooManyShapes { limit: SHAPE_LIMIT });
                if !self.diagnostics.contains(&error) {
                    self.diagnostics.push(error);
                }
                ShapeId::LEAF
            }
        }
    }

    /// Reports that `instance` needs more registers than the VM has.
    pub fn too_many_registers(&mut self, instance: InstanceId) {
        let data = self.db.instances.get(instance);
        let at = self.place_of(&data);
        let function = instance::show(self.db, instance);
        self.diagnostics
            .push(Diagnostic::codegen(at, CodegenErrorKind::TooManyRegisters { function }));
    }

    /// Reports that `instance` calls a function value whose signature
    /// passes the call window.
    pub fn calls_too_many_words(&mut self, instance: InstanceId) {
        let data = self.db.instances.get(instance);
        let at = self.place_of(&data);
        let function = instance::show(self.db, instance);
        let error = Diagnostic::codegen(at, CodegenErrorKind::CallsTooManyWords { function });
        if !self.diagnostics.contains(&error) {
            self.diagnostics.push(error);
        }
    }
}

/// A function's table entry before its code is written: what it runs, and
/// registers for its window, which `Gen::define` widens to its frame.
/// Without an ABI, one already reported, it takes no registers.
fn entry(kind: FnKind, abi: Option<&Abi>) -> FunctionBuf {
    let (narg, nret) = abi.map_or((0, 0), |abi| (abi.narg, abi.nret));
    FunctionBuf { kind, narg, nret, nreg: narg.max(nret) }
}
