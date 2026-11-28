use core::ops::Range;

#[cfg(feature = "alloc")]
use alloc::{vec, vec::Vec};

use crate::{
    Error, NativeFn,
    host::Syscode,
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

/// Bit position of the module id within a packed function reference.
const FN_REF_SHIFT: u32 = FunctionId::BITS;

/// Pack a module-qualified function reference into a word.
/// Layout: low `FunctionId::BITS` bits hold the function id, the next
/// `ModuleId::BITS` bits hold the module id.
#[inline(always)]
pub const fn pack_fn_ref(module: ModuleId, function: FunctionId) -> word {
    ((module as word) << FN_REF_SHIFT) | (function as word)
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
    pub function: FunctionId,
    pub sig: u64,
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
    Host {
        syscode: Syscode,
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
    /// Number of values the function returns
    pub nret: Reg,
    /// Number of registers the function uses
    pub nreg: Reg,
    /// Trap handlers, as a span into the module's handler table.
    pub handlers: HandlerSpan,
}

/// The unverified parts of a module, as produced by a compiler or loaded
/// from storage. Becomes a [`Module`] only through verification.
#[derive(Debug, Clone, Copy)]
pub struct RawModule<'m> {
    pub name: &'m str,
    pub instructions: &'m [Instruction],
    pub functions: &'m [Function],
    pub handlers: &'m [Handler],
    pub imports: &'m [Import<'m>],
    pub exports: &'m [Export<'m>],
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
///   end of `instructions`, so bytecode functions partition the code. Host,
///   native and extern functions own no code. `narg <= nreg` and `nret <= nreg`.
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
///   extern; for extern callees and `CALLR`/`TCALLR`, `a <= nreg`.
/// - **References.** `CALL`, `TCALL` and `FREF` function ids are below
///   `functions.len()`. Every `Extern { import }` is below `imports.len()`.
///   Every export names an existing non-extern function.
/// - **Handlers.** Every function's handler span lies inside `handlers`. Each
///   handler of a bytecode function has its pc range inside the function, its
///   `entry_pc` at an instruction start of the function and `catch_reg` below
///   the function's `nreg`.
///
/// The interpreter's memory safety does not depend on these invariants. They
/// guarantee that executing a verified module never:
///  - Indexes the module's tables out of range
///  - Decodes an unknown opcode
///  - Leaves the code of the running function
#[derive(Debug, Clone, Copy)]
pub struct Module<'m> {
    pub(crate) name: &'m str,
    pub(crate) instructions: &'m [Instruction],
    pub(crate) functions: &'m [Function],
    pub(crate) handlers: &'m [Handler],
    pub(crate) imports: &'m [Import<'m>],
    pub(crate) exports: &'m [Export<'m>],
}

impl<'m> Module<'m> {
    /// Wrap parts that have passed [`Module::verify`].
    #[inline]
    pub(crate) fn from_verified(raw: RawModule<'m>) -> Self {
        Self {
            name: raw.name,
            instructions: raw.instructions,
            functions: raw.functions,
            handlers: raw.handlers,
            imports: raw.imports,
            exports: raw.exports,
        }
    }

    #[inline(always)]
    pub fn name(&self) -> &'m str {
        self.name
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
    pub fn imports(&self) -> &'m [Import<'m>] {
        self.imports
    }

    #[inline(always)]
    pub fn exports(&self) -> &'m [Export<'m>] {
        self.exports
    }

    /// Function exported under `name`, if any.
    pub fn find_export(&self, name: &str) -> Option<FunctionId> {
        self.exports.iter().find(|e| e.name == name).map(|e| e.function)
    }

    /// Function `id`. Panics if `id` is not below `functions().len()`.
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
        // Ranges are emitted nested, so the last matching entry is the most
        // deeply nested one.
        span.iter().rev().find(|h| (h.start_pc <= pc) && (pc < h.end_pc))
    }
}

/// Total number of imports across `modules`: the required length of the
/// `links` buffer passed to [`link_modules`].
pub fn link_count(modules: &[Module<'_>]) -> usize {
    modules.iter().map(|m| m.imports.len()).sum()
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
        if modules[..mi].iter().any(|other| other.name == m.name) {
            return Err(Error::DuplicateModule(mi as ModuleId));
        }
    }

    let mut next = 0usize;
    for (mi, m) in modules.iter().enumerate() {
        let mid = mi as ModuleId;
        link_base[mi] = u32::try_from(next).map_err(|_| Error::LinkStorage)?;

        for (ii, imp) in m.imports.iter().enumerate() {
            let unresolved = Error::UnresolvedImport { module: mid, import: ii as ImportId };

            let target = modules.iter().position(|t| t.name == imp.module).ok_or(unresolved)?;
            let tmod = &modules[target];
            let tid = target as ModuleId;
            let export = tmod.exports.iter().find(|e| e.name == imp.name).ok_or(unresolved)?;
            if export.sig != imp.sig {
                return Err(Error::SignatureMismatch { module: mid, import: ii as ImportId });
            }
            let function = export.function;

            match tmod.functions.get(function as usize) {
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

/// A borrowed, read-only view of a linked set of modules: the unit the
/// interpreter executes. `Copy`; pass it by value into [`crate::run`].
///
/// [`ModuleId`]s are positions in `modules`. Module `i`'s resolved imports
/// start at `links[link_base[i]]`.
///
/// # Invariants
///
/// Established by [`ModuleSet::new`]: `link_base.len() == modules.len()`,
/// every module's link range lies inside `links`, and every link names an
/// existing non-extern function of a module in the set.
#[derive(Debug, Clone, Copy)]
pub struct ModuleSet<'s> {
    modules: &'s [Module<'s>],
    links: &'s [Link],
    link_base: &'s [u32],
}

impl<'s> ModuleSet<'s> {
    /// Build a view over modules linked by [`link_modules`], validating the
    /// link tables in full.
    pub fn new(modules: &'s [Module<'s>], links: &'s [Link], link_base: &'s [u32]) -> Result<Self, Error> {
        if (modules.len() > ((ModuleId::MAX as usize) + 1)) || (link_base.len() != modules.len()) {
            return Err(Error::LinkStorage);
        }

        for (mi, (m, &base)) in modules.iter().zip(link_base).enumerate() {
            let base = base as usize;
            let end = base.checked_add(m.imports.len()).ok_or(Error::LinkStorage)?;
            let Some(range) = links.get(base..end) else {
                return Err(Error::LinkStorage);
            };

            for (ii, link) in range.iter().enumerate() {
                let bad = Error::UnresolvedImport { module: mi as ModuleId, import: ii as ImportId };
                let target = modules.get(link.module as usize).ok_or(bad)?;
                match target.functions.get(link.function as usize) {
                    Some(f) if !matches!(f.ty, FnType::Extern { .. }) => {}
                    _ => return Err(bad),
                }
            }
        }

        Ok(Self { modules, links, link_base })
    }

    /// A set containing only `module`, which must have no imports. Its id is 0.
    pub fn single(module: &'s Module<'s>) -> Result<Self, Error> {
        const ONE_BASE: &[u32] = &[0];
        if !module.imports.is_empty() {
            return Err(Error::UnresolvedImport { module: 0, import: 0 });
        }
        Self::new(core::slice::from_ref(module), &[], ONE_BASE)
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
        self.modules.iter().position(|m| m.name == name).map(|i| i as ModuleId)
    }

    #[inline(always)]
    pub fn module(&self, id: ModuleId) -> Result<&'s Module<'s>, Error> {
        self.modules.get(id as usize).ok_or(Error::InvalidModule(id))
    }

    /// The resolved target of import `import` of module `module`.
    #[inline]
    pub fn link(&self, module: ModuleId, import: ImportId) -> Result<Link, Error> {
        let m = self.module(module)?;
        if (import as usize) >= m.imports.len() {
            return Err(Error::UnresolvedImport { module, import });
        }
        Ok(self.links[(self.link_base[module as usize] as usize) + (import as usize)])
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
        let f: &'s Function = &modules[link.module as usize].functions[link.function as usize];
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
        match m.functions.get(function as usize) {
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
}

#[cfg(feature = "alloc")]
impl<'m> ModuleSetBuf<'m> {
    /// Link `modules` into a set. Module ids are positions in `modules`.
    pub fn link(modules: Vec<Module<'m>>) -> Result<Self, Error> {
        let mut links = vec![Link::default(); link_count(&modules)];
        let mut link_base = vec![0u32; modules.len()];
        link_modules(&modules, &mut links, &mut link_base)?;
        Ok(Self { modules, links, link_base })
    }

    /// Borrowed view for execution.
    #[inline(always)]
    pub fn view(&self) -> ModuleSet<'_> {
        ModuleSet {
            modules: &self.modules,
            links: &self.links,
            link_base: &self.link_base,
        }
    }
}
