//! The linker: `Image` joins units into one program with one shape table,
//! and `Program` links its modules against a host's bindings.

use alloc::{
    boxed::Box,
    collections::BTreeMap,
    string::{String, ToString},
    vec::Vec,
};

use hex_vm::{Module, ModuleId, ModuleSetBuf};

use crate::{
    Bindings, NATIVE,
    error::LinkError,
    module::{ModuleBuf, Table},
    shape::{Shape, ShapeId},
    unit::{Unit, loaded_shape, reload_shape},
};

/// Units joined into one program: their modules, in the order given, with
/// every shape id rewritten to its id in the one shape table they share.
pub struct Image {
    modules: Vec<ModuleBuf>,
    shapes: Vec<Shape>,
    /// The path of every `#[resource]` struct a unit declares.
    resources: Vec<String>,
}

/// An image's modules as the VM reads them: each module's import, export
/// and syscall tables, borrowed from the image.
pub struct Program<'i> {
    image: &'i Image,
    tables: Box<[Table<'i>]>,
}

/// The merged shape table being built: the shapes in id order, and the id
/// of each.
struct Merged {
    shapes: Vec<Shape>,
    ids: BTreeMap<Shape, ShapeId>,
}

impl Merged {
    fn new() -> Merged {
        Merged {
            shapes: alloc::vec![Shape::Leaf],
            ids: BTreeMap::from([(Shape::Leaf, ShapeId::LEAF)]),
        }
    }

    /// The id of `shape`, added when it is new.
    fn intern(&mut self, shape: Shape) -> Result<ShapeId, LinkError> {
        if let Some(&id) = self.ids.get(&shape) {
            return Ok(id);
        }
        let id = ShapeId(u16::try_from(self.shapes.len()).map_err(|_| LinkError::TooManyShapes)?);
        self.shapes.push(shape.clone());
        self.ids.insert(shape, id);
        Ok(id)
    }

    /// Adds the shapes of `unit` and gives the merged id of each of the
    /// unit's own ids, in order.
    fn add(&mut self, unit: &Unit) -> Result<Vec<ShapeId>, LinkError> {
        let malformed = || LinkError::MalformedShapes { module: unit.module.name.clone() };
        if unit.shapes.first() != Some(&Shape::Leaf) {
            return Err(malformed());
        }
        let mut map: Vec<ShapeId> = Vec::with_capacity(unit.shapes.len());
        for shape in &unit.shapes {
            // A shape names only shapes before it, which are mapped already.
            let merged = shape
                .remap(|id| map.get(usize::from(id.0)).copied())
                .ok_or_else(malformed)?;
            map.push(self.intern(merged)?);
        }
        Ok(map)
    }
}

impl Image {
    /// Joins `units`, whose modules keep their order. Each unit's shapes
    /// are added to one table, every shape once, and each place its code
    /// loads a shape id is rewritten to the id in that table. No two of the
    /// types the units name may share a type id.
    pub fn new(units: Vec<Unit>) -> Result<Image, LinkError> {
        let mut merged = Merged::new();
        let mut modules = Vec::with_capacity(units.len());
        let mut resources = Vec::new();
        let mut type_names: BTreeMap<u64, String> = BTreeMap::new();
        for unit in units {
            let map = merged.add(&unit)?;
            let Unit {
                mut module,
                shape_sites,
                resources: declared,
                type_ids,
                ..
            } = unit;
            for (id, name) in type_ids {
                match type_names.get(&id) {
                    Some(first) if *first != name => {
                        return Err(LinkError::TypeIdCollision { first: first.clone(), second: name });
                    }
                    Some(_) => {}
                    None => {
                        type_names.insert(id, name);
                    }
                }
            }
            // Each site is rewritten once: a site listed twice would have
            // its merged id read back as a local one.
            let mut sites = shape_sites;
            sites.sort_unstable();
            if let Some(pair) = sites.windows(2).find(|pair| pair[0] == pair[1]) {
                return Err(LinkError::RepeatedSite { module: module.name.clone(), at: pair[0] });
            }
            for at in sites {
                let site = at as usize;
                let malformed = || LinkError::MalformedSite { module: module.name.clone(), at };
                let local = loaded_shape(&module.instructions, site).ok_or_else(malformed)?;
                let global = *map.get(usize::from(local.0)).ok_or_else(malformed)?;
                reload_shape(&mut module.instructions, site, global);
            }
            modules.push(module);
            resources.extend(declared);
        }
        Ok(Image { modules, shapes: merged.shapes, resources })
    }

    /// The modules, in the order of the units they came from.
    pub fn modules(&self) -> &[ModuleBuf] {
        &self.modules
    }

    /// The shape table every module's code allocates with, in id order.
    pub fn shapes(&self) -> &[Shape] {
        &self.shapes
    }

    /// The modules' tables, which the VM's modules borrow.
    pub fn program(&self) -> Program<'_> {
        Program {
            image: self,
            tables: self.modules.iter().map(ModuleBuf::tables).collect(),
        }
    }
}

impl<'i> Program<'i> {
    /// Verifies the modules and links them after the module of the
    /// bindings' natives, which is module 0, and resolves every syscall
    /// against the bindings. Static data is laid out from the bindings'
    /// `data_start`. Every resource a unit declares must be one the
    /// bindings provide, and the other way round.
    pub fn link<'a, B: Bindings>(&'a self, bindings: &'a B) -> Result<ModuleSetBuf<'a>, LinkError> {
        self.check_resources(bindings)?;
        let natives = Module::verify_alloc(bindings.natives())
            .map_err(|error| LinkError::Verify { module: NATIVE.to_string(), error })?;
        let mut modules = Vec::with_capacity(1 + self.tables.len());
        modules.push(natives);
        for (module, table) in self.image.modules.iter().zip(&self.tables) {
            let verified = Module::verify_alloc(module.raw(table))
                .map_err(|error| LinkError::Verify { module: module.name.clone(), error })?;
            modules.push(verified);
        }
        ModuleSetBuf::link(modules, bindings, bindings.data_start()).map_err(|error| self.named(error))
    }

    /// Checks that the bindings provide every resource a unit declares,
    /// and nothing else (spec 12.3.18).
    fn check_resources<B: Bindings>(&self, bindings: &B) -> Result<(), LinkError> {
        let declared = &self.image.resources;
        if let Some(path) = declared
            .iter()
            .find(|&path| !bindings.resources().any(|provided| provided == path))
        {
            return Err(LinkError::NotProvided { kind: "resource", path: path.clone() });
        }
        match bindings
            .resources()
            .find(|&path| !declared.iter().any(|declared| declared == path))
        {
            Some(path) => Err(LinkError::Undeclared(path.to_string())),
            None => Ok(()),
        }
    }

    /// `error`, naming the native or syscall it is about when it is about
    /// one. Module 0 is the natives' module, and module `i + 1` is the
    /// image's module `i`.
    fn named(&self, error: hex_vm::Error) -> LinkError {
        use hex_vm::Error as VmError;
        let module = |id: ModuleId| self.image.modules.get(usize::from(id).wrapping_sub(1));
        let native = |id: ModuleId, import: hex_vm::ImportId| {
            let import = module(id)?.imports.get(usize::from(import))?;
            (import.module == NATIVE).then(|| import.name.clone())
        };
        let syscall =
            |id: ModuleId, entry: hex_vm::SyscallId| Some(module(id)?.syscalls.get(entry as usize)?.name.clone());
        let found = match error {
            VmError::UnresolvedImport { module, import } => {
                native(module, import).map(|path| LinkError::NotProvided { kind: "native", path })
            }
            VmError::SignatureMismatch { module, import } => {
                native(module, import).map(|path| LinkError::Mismatched { kind: "native", path })
            }
            VmError::UnresolvedSyscall { module, syscall: entry } => {
                syscall(module, entry).map(|path| LinkError::NotProvided { kind: "syscall", path })
            }
            VmError::SyscallMismatch { module, syscall: entry } => {
                syscall(module, entry).map(|path| LinkError::Mismatched { kind: "syscall", path })
            }
            _ => None,
        };
        found.unwrap_or(LinkError::Link(error))
    }
}
