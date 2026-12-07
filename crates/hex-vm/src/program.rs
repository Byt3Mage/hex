use core::ops::Range;

#[cfg(feature = "alloc")]
use alloc::{vec, vec::Vec};

use crate::{
    Error, NativeFn,
    host::{Syscalls, Syscode},
    instruction::{Instruction, Reg},
    word,
};

/// Function ID, local to a single module.
pub type FunctionId = u16;
/// Constant ID, local to a single module.
pub type ConstantId = u16;
/// Import slot, local to a single module's import table.
pub type ImportId = u16;
/// Identifies a module within a [`ModuleSet`].
pub type ModuleId = u16;
/// Syscall slot, local to a single module's syscall table.
pub type SyscallId = u32;

/// Bit position of the module id within a packed function reference.
const FN_REF_SHIFT: u32 = FunctionId::BITS;

/// Pack a module-qualified function reference into a word.
/// Layout: low `FunctionId::BITS` bits hold the function id, the next
/// `ModuleId::BITS` bits hold the module id.
#[inline(always)]
pub const fn pack_fn_ref(module: ModuleId, function: FunctionId) -> word {
    ((module as word) << FN_REF_SHIFT) | (function as word)
}

/// Each module's static data starts at a multiple of this many bytes, so an
/// object aligned within a module's data is aligned in memory too.
pub const DATA_ALIGN: word = 16;

/// A word of a module's static data that holds an address or a function
/// reference, written when the data is loaded into memory
/// ([`ModuleSet::load_data`]). The word is 8 bytes, little-endian.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Relocation {
    /// Byte offset of the word within the module's data.
    pub offset: u32,
    pub target: RelocTarget,
}

/// What a relocated word holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocTarget {
    /// The address of byte `offset` of the same module's data.
    Data { offset: u32 },
    /// A packed reference to function `function` of the same module,
    /// resolved through imports as `FREF` resolves it.
    Function { function: FunctionId },
}

/// Inverse of [`pack_fn_ref`].
#[inline(always)]
pub const fn unpack_fn_ref(w: word) -> (ModuleId, FunctionId) {
    ((w >> FN_REF_SHIFT) as ModuleId, w as FunctionId)
}

/// A function imported from another module, named by module name and export name.
/// `sig` is an opaque signature tag chosen by the compiler; linking requires it
/// to equal the tag of the export it resolves to.
#[derive(Debug, Clone, Copy)]
pub struct Import<'m> {
    pub module: &'m str,
    pub name: &'m str,
    pub sig: u64,
}

/// A function made visible to other modules under `name`, with the opaque
/// signature tag `sig` that importers must match.
#[derive(Debug, Clone, Copy)]
pub struct Export<'m> {
    pub name: &'m str,
    pub func: FunctionId,
    pub sig: u64,
}

/// A syscall a module makes, named by the host's name for it. `sig` is an
/// opaque signature tag chosen by the compiler, and `narg` and `nret` the
/// registers the call passes and gets back; linking requires all three to
/// equal the host's. `SYSCALL` names it by its index in the module's
/// syscall table, and carries the same counts.
#[derive(Debug, Clone, Copy)]
pub struct Syscall<'m> {
    pub name: &'m str,
    pub sig: u64,
    pub narg: Reg,
    pub nret: Reg,
}

/// A resolved import: the module and function it refers to within one [`ModuleSet`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Link {
    pub module: ModuleId,
    pub function: FunctionId,
}

#[derive(Debug, Clone, Copy)]
pub enum FnType {
    Hxvm {
        entry_pc: usize,
    },
    Native {
        ptr: NativeFn,
    },
    /// Defined in another module. `import` indexes this module's import table;
    /// the target is found through the [`ModuleSet`]'s link table.
    Extern {
        import: ImportId,
    },
}

impl FnType {
    pub fn entry_pc(&self) -> Result<usize, Error> {
        match self {
            Self::Hxvm { entry_pc } => Ok(*entry_pc),
            _ => Err(Error::NotBytecode),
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

/// A function's handler table is a contiguous span of the module-wide
/// [`Handler`] table, addressed by index. Keeps [`Function`] `Copy`
/// and free of owned storage.
#[derive(Debug, Clone, Copy, Default)]
pub struct HandlerSpan {
    pub start: u32,
    pub end: u32,
}

impl HandlerSpan {
    #[inline(always)]
    fn into_range(self) -> Range<usize> {
        (self.start as usize)..(self.end as usize)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Function {
    /// Function callable type
    pub ty: FnType,
    /// Number of arguments the function expects
    pub narg: Reg,
    /// Number of words the function returns
    pub nret: Reg,
    /// Number of registers the function uses
    pub nreg: Reg,
    /// Trap handlers, as a span into the module's handler table.
    pub handlers: HandlerSpan,
}

/// The unverified parts of a module, as produced by a compiler or loaded
/// from storage. Becomes a [`Module`] only through verification.
///
/// `data` is the module's static data: bytes copied into linear memory when
/// the module set is loaded, at an address fixed by the set's layout, with
/// the words listed in `relocations` filled in there. Code reaches it with
/// `DADDR`.
///
/// `syscalls` is the module's syscall table, which `SYSCALL` indexes and
/// linking resolves to the host's syscodes.
#[derive(Debug, Clone, Copy)]
pub struct RawModule<'m> {
    pub name: &'m str,
    pub instructions: &'m [Instruction],
    pub functions: &'m [Function],
    pub handlers: &'m [Handler],
    pub imports: &'m [Import<'m>],
    pub exports: &'m [Export<'m>],
    pub syscalls: &'m [Syscall<'m>],
    pub data: &'m [u8],
    pub relocations: &'m [Relocation],
}

/// A borrowed, read-only view of one verified module.
///
/// All slices share one lifetime. Point them at `&'static` data (flash/ROM),
/// stack/`static` arrays, or owned buffers. A module holds no per-VM state,
/// so one module can be shared by any number of [`ModuleSet`]s and VMs.
///
/// # Invariants
///
/// A `Module` is only constructed by [`Module::verify`], which establishes:
///
/// - **Layout.** Bytecode functions appear in function-id order with strictly
///   increasing `entry_pc`, the first at pc 0. A bytecode function's code runs
///   from its `entry_pc` to the next bytecode function's `entry_pc`, or to the
///   end of `instructions`, so bytecode functions partition the code. Native
///   and extern functions own no code. `narg <= nreg` and `nret <= nreg`.
/// - **Decoding.** Every instruction has a known opcode, and its trailing words
///   (inline constants, compare-branch targets, jump-table entries) lie inside
///   its function.
/// - **Control flow.** Every branch, jump-table and handler target is the first
///   word of an instruction in the same function. The last instruction of each
///   function is `RET`, `TCALL`, `TCALLR`, `JMP`, `JTABLE`, `HALT`, `THROW` or
///   `UNREACHABLE`, so execution never runs past the end of a function and the
///   return pc of every call is the first word of an instruction.
/// - **Registers.** Every register operand is below the function's `nreg`.
///   For `CALL` and `TCALL`, `a + callee.narg <= nreg` when the callee is not
///   extern; for extern callees and `CALLR`/`TCALLR`, `a <= nreg`. For
///   `SYSCALL`, `a + max(narg, nret) <= nreg`.
/// - **References.** `CALL`, `TCALL` and `FREF` function ids are below
///   `functions.len()`. Every `Extern { import }` is below `imports.len()`.
///   Every `SYSCALL` index is below `syscalls.len()`, which fits in a
///   [`SyscallId`]. Every export names an existing non-extern function.
/// - **Handlers.** Every function's handler span lies inside `handlers`. Each
///   handler of a bytecode function has its pc range inside the function, its
///   `entry_pc` at an instruction start of the function and `catch_reg` below
///   the function's `nreg`.
/// - **Data.** `data` is shorter than 2³² bytes. Every `DADDR` offset is at
///   most `data.len()`. Every relocated word lies inside `data`, every
///   `RelocTarget::Data` offset is at most `data.len()`, and every
///   `RelocTarget::Function` id is below `functions.len()`.
///
/// The interpreter's memory safety does not depend on these invariants. They
/// guarantee that executing a verified module never:
///  - Indexes the module's tables out of range
///  - Decodes an unknown opcode
///  - Leaves the code of the running function
#[derive(Debug, Clone, Copy)]
#[repr(transparent)]
pub struct Module<'m> {
    pub(crate) raw: RawModule<'m>,
}

impl<'m> Module<'m> {
    #[inline(always)]
    pub fn name(&self) -> &'m str {
        self.raw.name
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.raw.instructions.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.raw.instructions.is_empty()
    }

    #[inline(always)]
    pub fn functions(&self) -> &'m [Function] {
        self.raw.functions
    }

    #[inline(always)]
    pub fn instructions(&self) -> &'m [Instruction] {
        self.raw.instructions
    }

    #[inline(always)]
    pub fn handlers(&self) -> &'m [Handler] {
        self.raw.handlers
    }

    #[inline(always)]
    pub fn imports(&self) -> &'m [Import<'m>] {
        self.raw.imports
    }

    #[inline(always)]
    pub fn exports(&self) -> &'m [Export<'m>] {
        self.raw.exports
    }

    #[inline(always)]
    pub fn syscalls(&self) -> &'m [Syscall<'m>] {
        self.raw.syscalls
    }

    #[inline(always)]
    pub fn data(&self) -> &'m [u8] {
        self.raw.data
    }

    #[inline(always)]
    pub fn relocations(&self) -> &'m [Relocation] {
        self.raw.relocations
    }

    /// Function exported under `name`, if any.
    pub fn find_export(&self, name: &str) -> Option<FunctionId> {
        self.raw.exports.iter().find(|e| e.name == name).map(|e| e.func)
    }

    /// Function `id`. Panics if `id` is not below `functions().len()`.
    #[inline(always)]
    pub fn function(&self, id: FunctionId) -> &'m Function {
        &self.raw.functions[id as usize]
    }

    #[inline(always)]
    pub fn instruction(&self, pc: usize) -> Instruction {
        self.raw.instructions[pc]
    }

    /// Most-deeply-nested handler covering `pc` within `func`, if any.
    #[inline]
    pub fn handler_for(&self, func: FunctionId, pc: usize) -> Option<&'m Handler> {
        let span = self.function(func).handlers.into_range();
        let span = &self.raw.handlers[span];
        // Ranges are emitted nested, so the last matching entry is the most
        // deeply nested one.
        span.iter().rev().find(|h| (h.start_pc <= pc) && (pc < h.end_pc))
    }
}

/// Total number of imports across `modules`: the required length of the
/// `links` buffer passed to [`link_modules`].
pub fn link_count(modules: &[Module<'_>]) -> usize {
    modules.iter().map(|m| m.raw.imports.len()).sum()
}

/// Resolve every import of every module against the exports of the modules in
/// the same slice. Module ids are positions in `modules`.
///
/// On success, module `i`'s resolved imports occupy
/// `links[link_base[i] .. link_base[i] + modules[i].imports.len()]`.
/// `link_base.len()` must equal `modules.len()` and `links.len()` must be at
/// least [`link_count`]. Module names must be unique. An export must name a
/// function defined in its own module; re-exporting an import is rejected.
/// Each import's signature tag must equal its export's.
pub fn link_modules(modules: &[Module<'_>], links: &mut [Link], link_base: &mut [u32]) -> Result<(), Error> {
    if (modules.len() > ((ModuleId::MAX as usize) + 1)) || (link_base.len() != modules.len()) {
        return Err(Error::LinkStorage);
    }

    for (mi, m) in modules.iter().enumerate() {
        if modules[..mi].iter().any(|other| other.name() == m.name()) {
            return Err(Error::DuplicateModule(mi as ModuleId));
        }
    }

    let mut next = 0usize;
    for (mi, m) in modules.iter().enumerate() {
        let mid = mi as ModuleId;
        link_base[mi] = u32::try_from(next).map_err(|_| Error::LinkStorage)?;

        for (ii, imp) in m.imports().iter().enumerate() {
            let unresolved = Error::UnresolvedImport { module: mid, import: ii as ImportId };

            let target = modules.iter().position(|t| t.name() == imp.module).ok_or(unresolved)?;
            let tmod = &modules[target];
            let tid = target as ModuleId;
            let export = tmod.exports().iter().find(|e| e.name == imp.name).ok_or(unresolved)?;
            if export.sig != imp.sig {
                return Err(Error::SignatureMismatch { module: mid, import: ii as ImportId });
            }
            let function = export.func;

            match tmod.functions().get(function as usize) {
                Some(f) if matches!(f.ty, FnType::Extern { .. }) => {
                    return Err(Error::ExternTarget { module: tid, function });
                }
                Some(_) => {}
                None => return Err(Error::InvalidFunction { module: tid, function }),
            }

            *links.get_mut(next).ok_or(Error::LinkStorage)? = Link { module: tid, function };
            next += 1;
        }
    }

    Ok(())
}

/// Total number of syscalls across `modules`: the required length of the
/// `syscodes` buffer passed to [`link_syscalls`].
pub fn syscall_count(modules: &[Module<'_>]) -> usize {
    modules.iter().map(|m| m.raw.syscalls.len()).sum()
}

/// Resolve every syscall of every module to the syscode `host` answers it
/// by. Module ids are positions in `modules`.
///
/// On success, module `i`'s syscodes occupy
/// `syscodes[syscode_base[i] .. syscode_base[i] + modules[i].syscalls.len()]`,
/// in table order. `syscode_base.len()` must equal `modules.len()` and
/// `syscodes.len()` must be at least [`syscall_count`]. Each syscall's
/// signature tag and register counts must equal the host's.
pub fn link_syscalls(
    modules: &[Module<'_>],
    host: &impl Syscalls,
    syscodes: &mut [Syscode],
    syscode_base: &mut [u32],
) -> Result<(), Error> {
    if syscode_base.len() != modules.len() {
        return Err(Error::LinkStorage);
    }
    let mut next = 0usize;
    for (mi, m) in modules.iter().enumerate() {
        let module = mi as ModuleId;
        syscode_base[mi] = u32::try_from(next).map_err(|_| Error::LinkStorage)?;
        for (si, call) in m.syscalls().iter().enumerate() {
            let syscall = si as SyscallId;
            let found = host
                .find(call.name)
                .ok_or(Error::UnresolvedSyscall { module, syscall })?;
            if (found.sig != call.sig) || (found.narg != call.narg) || (found.nret != call.nret) {
                return Err(Error::SyscallMismatch { module, syscall });
            }
            *syscodes.get_mut(next).ok_or(Error::LinkStorage)? = found.code;
            next += 1;
        }
    }
    Ok(())
}

/// Place the static data of `modules` one after another from `start`, each
/// module's at the next multiple of [`DATA_ALIGN`]. The embedder picks
/// `start` to suit its own use of low memory; it should be above 0 so that
/// address 0 stays free to mean null. Writes module `i`'s data
/// address to `data_base[i]` and gives the end of the last module's data:
/// the first address after the static data. `data_base.len()` must equal
/// `modules.len()`.
pub fn layout_data(modules: &[Module<'_>], start: word, data_base: &mut [word]) -> Result<word, Error> {
    if data_base.len() != modules.len() {
        return Err(Error::DataLayout);
    }
    let mut next = start;
    for (m, base) in modules.iter().zip(data_base.iter_mut()) {
        next = next.checked_next_multiple_of(DATA_ALIGN).ok_or(Error::DataLayout)?;
        *base = next;
        next = next.checked_add(m.data().len() as word).ok_or(Error::DataLayout)?;
    }
    Ok(next)
}

/// A borrowed, read-only view of a linked set of modules: the unit the
/// interpreter executes. `Copy`; pass it by word into [`crate::run`].
///
/// [`ModuleId`]s are positions in `modules`. Module `i`'s resolved imports
/// start at `links[link_base[i]]`, its syscodes at
/// `syscodes[syscode_base[i]]`, and its static data is at memory address
/// `data_base[i]` once [`ModuleSet::load_data`] has copied it there.
///
/// # Invariants
///
/// Established by [`ModuleSet::new`]: `link_base.len() == modules.len()`,
/// every module's link range lies inside `links`, and every link names an
/// existing non-extern function of a module in the set.
/// `syscode_base.len() == modules.len()`, and every module's syscode range
/// lies inside `syscodes`, resolved against the host whose fingerprint is
/// `host` ([`Syscalls::fingerprint`]). `data_base.len() == modules.len()`, and the
/// modules' data ranges
/// `data_base[i] .. data_base[i] + data.len()` lie in module order without
/// overlapping or overflowing a word.
#[derive(Debug, Clone, Copy)]
pub struct ModuleSet<'s> {
    modules: &'s [Module<'s>],
    links: &'s [Link],
    link_base: &'s [u32],
    syscodes: &'s [Syscode],
    syscode_base: &'s [u32],
    host: u64,
    data_base: &'s [word],
}

impl<'s> ModuleSet<'s> {
    /// Build a view over modules linked by [`link_modules`] and
    /// [`link_syscalls`] and laid out by [`layout_data`], validating the
    /// link tables, the syscode tables and the data layout in full.
    pub fn new(
        modules: &'s [Module<'s>],
        links: &'s [Link],
        link_base: &'s [u32],
        syscodes: &'s [Syscode],
        syscode_base: &'s [u32],
        host: u64,
        data_base: &'s [word],
    ) -> Result<Self, Error> {
        if (modules.len() > ((ModuleId::MAX as usize) + 1)) || (link_base.len() != modules.len()) {
            return Err(Error::LinkStorage);
        }

        if data_base.len() != modules.len() {
            return Err(Error::DataLayout);
        }
        let mut data_end: word = 0;
        for (m, &base) in modules.iter().zip(data_base) {
            if base < data_end {
                return Err(Error::DataLayout);
            }
            data_end = base.checked_add(m.data().len() as word).ok_or(Error::DataLayout)?;
        }

        for (mi, (m, &base)) in modules.iter().zip(link_base).enumerate() {
            let base = base as usize;
            let end = base.checked_add(m.imports().len()).ok_or(Error::LinkStorage)?;
            let Some(range) = links.get(base..end) else {
                return Err(Error::LinkStorage);
            };

            for (ii, link) in range.iter().enumerate() {
                let bad = Error::UnresolvedImport { module: mi as ModuleId, import: ii as ImportId };
                let target = modules.get(link.module as usize).ok_or(bad)?;
                match target.functions().get(link.function as usize) {
                    Some(f) if !matches!(f.ty, FnType::Extern { .. }) => {}
                    _ => return Err(bad),
                }
            }
        }

        if syscode_base.len() != modules.len() {
            return Err(Error::LinkStorage);
        }

        for (m, &base) in modules.iter().zip(syscode_base) {
            let base = base as usize;
            let end = base.checked_add(m.syscalls().len()).ok_or(Error::LinkStorage)?;
            if end > syscodes.len() {
                return Err(Error::LinkStorage);
            }
        }

        Ok(Self {
            modules,
            links,
            link_base,
            syscodes,
            syscode_base,
            host,
            data_base,
        })
    }

    /// A set containing only `module`, which must have no imports and no
    /// syscalls. Its id is 0, and its static data is at address `data_base`.
    pub fn single(module: &'s Module<'s>, data_base: &'s word) -> Result<Self, Error> {
        const ONE_BASE: &[u32] = &[0];
        if !module.imports().is_empty() {
            return Err(Error::UnresolvedImport { module: 0, import: 0 });
        }
        if !module.syscalls().is_empty() {
            return Err(Error::UnresolvedSyscall { module: 0, syscall: 0 });
        }
        Self::new(
            core::slice::from_ref(module),
            &[],
            ONE_BASE,
            &[],
            ONE_BASE,
            0,
            core::slice::from_ref(data_base),
        )
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.modules.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.modules.is_empty()
    }

    #[inline(always)]
    pub fn modules(&self) -> &'s [Module<'s>] {
        self.modules
    }

    /// Id of the module named `name`, if present.
    pub fn find(&self, name: &str) -> Option<ModuleId> {
        self.modules
            .iter()
            .position(|m| m.name() == name)
            .map(|i| i as ModuleId)
    }

    #[inline(always)]
    pub fn module(&self, id: ModuleId) -> Result<&'s Module<'s>, Error> {
        self.modules.get(id as usize).ok_or(Error::InvalidModule(id))
    }

    /// The resolved target of import `import` of module `module`.
    #[inline]
    pub fn link(&self, module: ModuleId, import: ImportId) -> Result<Link, Error> {
        let m = self.module(module)?;
        if (import as usize) >= m.imports().len() {
            return Err(Error::UnresolvedImport { module, import });
        }
        Ok(self.links[(self.link_base[module as usize] as usize) + (import as usize)])
    }

    /// The syscodes of module `id`'s syscall table, in table order.
    #[inline]
    pub fn syscodes(&self, id: ModuleId) -> Result<&'s [Syscode], Error> {
        let m = self.module(id)?;
        let base = self.syscode_base[id as usize] as usize;
        // In range: checked by `new`.
        Ok(&self.syscodes[base..(base + m.syscalls().len())])
    }

    /// The fingerprint of the host the set's syscalls were resolved
    /// against ([`Syscalls::fingerprint`]): its syscodes are only right for
    /// a host with the same one.
    #[inline(always)]
    pub fn host(&self) -> u64 {
        self.host
    }

    /// The memory address of module `id`'s static data.
    #[inline(always)]
    pub fn data_base(&self, id: ModuleId) -> Result<word, Error> {
        self.data_base.get(id as usize).copied().ok_or(Error::InvalidModule(id))
    }

    /// The first address after every module's static data, or 0 for an
    /// empty set. Memory from here on is free for the language runtime's
    /// own use, such as its heap and shadow stack.
    pub fn data_end(&self) -> word {
        match (self.modules.last(), self.data_base.last()) {
            // In range: checked by `new`.
            (Some(m), Some(&base)) => base + (m.data().len() as word),
            _ => 0,
        }
    }

    /// Copy every module's static data into `memory` at its data address
    /// and fill in its relocations. Call it once before running, and again
    /// only to reset the data, since running code may write to memory.
    /// Fails with [`Error::DataOutOfMemory`], writing nothing, when `memory`
    /// is shorter than [`ModuleSet::data_end`].
    pub fn load_data(&self, memory: &mut [u8]) -> Result<(), Error> {
        let need = usize::try_from(self.data_end()).map_err(|_| Error::DataLayout)?;
        if need > memory.len() {
            return Err(Error::DataOutOfMemory { need, have: memory.len() });
        }
        for (mi, (m, &base)) in self.modules.iter().zip(self.data_base).enumerate() {
            // Below `data_end`, so in range and within `usize`.
            let start = base as usize;
            memory[start..(start + m.data().len())].copy_from_slice(m.data());
            for r in m.relocations() {
                let word: word = match r.target {
                    RelocTarget::Data { offset } => base + (offset as word),
                    RelocTarget::Function { function } => {
                        let (module, function, _) = self.resolve(mi as ModuleId, function)?;
                        pack_fn_ref(module, function)
                    }
                };
                // Inside the module's data: checked by verification.
                let at = start + (r.offset as usize);
                memory[at..(at + 8)].copy_from_slice(&word.to_le_bytes());
            }
        }
        Ok(())
    }

    /// The function that executes for import `import` of module `module`.
    #[inline]
    pub fn resolve_import(
        &self,
        module: ModuleId,
        import: ImportId,
    ) -> Result<(ModuleId, FunctionId, &'s Function), Error> {
        let link = self.link(module, import)?;
        let modules: &'s [Module<'s>] = self.modules;
        // Every link names an existing non-extern function (type invariant).
        let f: &'s Function = &modules[link.module as usize].functions()[link.function as usize];
        Ok((link.module, link.function, f))
    }

    /// The function that executes when `function` of `module` is called:
    /// the function itself, or its import target if it is [`FnType::Extern`].
    #[inline]
    pub fn resolve(
        &self,
        module: ModuleId,
        function: FunctionId,
    ) -> Result<(ModuleId, FunctionId, &'s Function), Error> {
        let m = self.module(module)?;
        match m.functions().get(function as usize) {
            Some(f) => match f.ty {
                FnType::Extern { import } => self.resolve_import(module, import),
                _ => Ok((module, function, f)),
            },
            None => Err(Error::InvalidFunction { module, function }),
        }
    }
}

/// Owned, linked module set. Only available with the `alloc` feature.
#[cfg(feature = "alloc")]
#[derive(Debug, Clone)]
pub struct ModuleSetBuf<'m> {
    modules: Vec<Module<'m>>,
    links: Vec<Link>,
    link_base: Vec<u32>,
    syscodes: Vec<Syscode>,
    syscode_base: Vec<u32>,
    host: u64,
    data_base: Vec<word>,
}

#[cfg(feature = "alloc")]
impl<'m> ModuleSetBuf<'m> {
    /// Link `modules` into a set, their syscalls against `host`, with their
    /// static data laid out from address `data_start` by [`layout_data`].
    /// Module ids are positions in `modules`.
    pub fn link(modules: Vec<Module<'m>>, host: &impl Syscalls, data_start: word) -> Result<Self, Error> {
        let mut links = vec![Link::default(); link_count(&modules)];
        let mut link_base = vec![0u32; modules.len()];
        link_modules(&modules, &mut links, &mut link_base)?;
        let mut syscodes = vec![0 as Syscode; syscall_count(&modules)];
        let mut syscode_base = vec![0u32; modules.len()];
        link_syscalls(&modules, host, &mut syscodes, &mut syscode_base)?;
        let mut data_base = vec![0 as word; modules.len()];
        layout_data(&modules, data_start, &mut data_base)?;
        Ok(Self {
            modules,
            links,
            link_base,
            syscodes,
            syscode_base,
            host: host.fingerprint(),
            data_base,
        })
    }

    /// Borrowed view for execution.
    #[inline(always)]
    pub fn view(&self) -> ModuleSet<'_> {
        ModuleSet {
            modules: &self.modules,
            links: &self.links,
            link_base: &self.link_base,
            syscodes: &self.syscodes,
            syscode_base: &self.syscode_base,
            host: self.host,
            data_base: &self.data_base,
        }
    }
}
