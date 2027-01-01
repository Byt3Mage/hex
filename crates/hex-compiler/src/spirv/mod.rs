//! The shaders of a program (spec 14.9), and the back end that writes them as SPIR-V.
//!
//! A shader is made when code that runs at compile time calls `core::spirv::compile` with its
//! entry points. What it gives is static data, as any other value is.
//!
//! - `mod`: that call, and the second program.
//! - `carry`: takes a function of the program over to the second one.
//! - `inline`: puts all that an entry point calls into one body.
//! - `shape`: the numbers that a value is made of.
//! - `lower`: writes each block of that body as SPIR-V.
//! - `structure`: puts the blocks in order, and says where paths meet again.
//! - `counted`: which loops end by themselves.
//! - `tidy`: removes what nothing needs.
//! - `module`: types, constants, and the words of it all.
//!
//! # The second program
//!
//! A shader is for another target than the program, where a `usize` has another size, and `comptime
//! if` may choose other code. Everything that is known of a program depends on its target. So the
//! shaders have a database of their own, for the same packages (`Db::for_shaders`). It has the
//! names in the files from the first, and works everything else out for what shaders reach. Only
//! one of the two has the files at a time (`Db::lend_files`).

mod carry;
mod counted;
mod inline;
mod lower;
mod module;
mod shape;
mod structure;
#[cfg(test)]
mod tests;
mod tidy;

use hex_syntax::{fx::HashMap, span::Span};

use crate::{
    bodies::tree::FnRef,
    db::Db,
    diagnostics::{Diagnostic, DiagnosticKind},
    eval::{DataId, Spot},
    mir::instance::Code,
    source::FileId,
    types::ty::{Arg, Field, TyId, TyKind},
};
use carry::{Function, Maker, Reader};
use module::Module;

/// The shaders that were made so far.
#[derive(Default)]
pub(crate) struct Shaders {
    /// The second program, once there is a shader
    second: Option<Box<Db>>,
    /// By the call of `compile` that made it, the words and how many there are. `None` for one with
    /// an error.
    made: HashMap<FnRef, Option<(DataId, u64)>>,
    written: Vec<Shader>,
}

/// A shader as a file has it
#[derive(Clone, Debug)]
pub struct Shader {
    /// The constant that has it, or the function that makes it
    pub name: String,
    pub words: Vec<u32>,
}

/// An entry point, as `core::spirv::Entry` says it
#[derive(Clone, Debug)]
struct Entry<T> {
    name: String,
    stage: u32,
    modes: Vec<(u32, Vec<u32>)>,
    run: T,
}

/// Why a shader is not made
#[derive(Clone, Debug)]
pub(crate) enum Stop {
    /// What is wrong with it is reported.
    Reported,
    /// The compiler did not expect this of a program without errors.
    Mistake(String),
}

impl Db {
    /// The shaders that were made so far, in that order
    pub fn shaders(&self) -> &[Shader] {
        &self.shaders.written
    }

    /// The words of the shader that `of`, a call of `core::spirv::compile`, makes, and how many
    /// there are. `None` when it has an error, which is reported.
    pub(crate) fn shader(&mut self, of: FnRef) -> Option<(DataId, u64)> {
        if let Some(&known) = self.shaders.made.get(&of) {
            return known;
        }
        let place = self.place_of_shader();
        let made = match self.make_shader(of, place) {
            Ok(words) => {
                let count = words.len() as u64;
                let data = self.words_data(&words);
                let name = self.name_of_shader();
                self.shaders.written.push(Shader { name, words });
                Some((data, count))
            }
            Err(what) => {
                if let Some(what) = what {
                    self.late_any(Diagnostic {
                        file: place.0,
                        span: place.1,
                        kind: DiagnosticKind::Shader(what),
                    });
                }
                None
            }
        };
        self.shaders.made.insert(of, made);
        made
    }

    /// The value that is being computed first of all, which the program has the shader in
    fn root_of_shader(&self) -> Option<Code> {
        self.eval_root()
    }

    fn name_of_shader(&self) -> String {
        match self.root_of_shader().and_then(|code| self.def_of(code)) {
            Some(def) => self.canonical_path(self.written_as(def)),
            None => "shader".to_string(),
        }
    }

    fn place_of_shader(&mut self) -> (FileId, Span) {
        let def = self.root_of_shader().and_then(|code| self.def_of(code));
        let def = def.unwrap_or_else(|| self.package_items(Db::CORE).root);
        let def = self.written_as(def);
        (self.def(def).file, self.def_span(def))
    }

    /// The words of the shader. What is wrong with it is reported already when there is no message.
    fn make_shader(&mut self, of: FnRef, place: (FileId, Span)) -> Result<Vec<u32>, Option<String>> {
        let (entries, has_checks) = self.entries(of).map_err(Some)?;
        // The packages as they are while macros run are not those that the program has.
        let is_kept = self.macros.version().is_none();
        let kept = if is_kept { self.shaders.second.take() } else { None };
        let mut second = match kept {
            Some(second) => second,
            None => Box::new(self.for_shaders()),
        };
        self.lend_files(&mut second);
        let made = second.write_shader(&entries, has_checks, place);
        let found = second.take_late(0);
        self.lend_files(&mut second);
        if is_kept {
            self.shaders.second = Some(second);
        }
        let is_wrong = made.is_err();
        for own in found {
            self.late_any(own);
        }
        if is_wrong && matches!(made, Err(None)) {
            let name = self.name_of_shader();
            self.note(place.0, place.1, format!("this is in the shader of `{name}`"));
        }
        made
    }

    /// The entry points that `of`, a call of `core::spirv::compile`, is given, and whether the
    /// shader has checks.
    fn entries(&mut self, of: FnRef) -> Result<(Vec<Entry<Function>>, bool), String> {
        let args = self.types.list(of.args).to_vec();
        let mut values = args.into_iter().filter_map(|arg| match arg {
            Arg::Value(value) => Some(value),
            _ => None,
        });
        let mut next = || {
            values
                .next()
                .ok_or_else(|| "a shader is made without its entry points".to_string())
        };
        let (_count, entries, checks) = (next()?, next()?, next()?);
        let has_checks = self.types.value(checks).as_constant() != Some(0);
        let Some(data) = self.types.value(entries).as_data() else {
            return Err("a shader has at least one entry point".to_string());
        };
        let ty = self.type_of_data(data);
        let TyKind::Array(entry, count) = self.types.kind(ty) else {
            return Err("the entry points of a shader are no array".to_string());
        };
        let count = self.types.value(count).as_constant().unwrap_or(0) as u64;
        let size = self.layout(entry).map_or(0, |layout| layout.size);
        let mut found = Vec::with_capacity(count as usize);
        for index in 0..count {
            found.push(self.entry(Spot::from(data).plus(index * size), entry)?);
        }
        Ok((found, has_checks))
    }

    fn entry(&mut self, spot: Spot, ty: TyId) -> Result<Entry<Function>, String> {
        let (name, _) = self.named_part(spot, ty, "name")?;
        let name = self.text_at(name);
        let (stage, stage_ty) = self.named_part(spot, ty, "stage")?;
        let (stage, _) = self.named_part(stage, stage_ty, "number")?;
        let stage = self.word_at(stage);
        let (modes, modes_ty) = self.named_part(spot, ty, "modes")?;
        let mut all = Vec::new();
        for (mode, ty) in self.elements(modes, modes_ty) {
            all.push(self.numbered(mode, ty)?);
        }
        let (run, _) = self.named_part(spot, ty, "run")?;
        let Some(run) = self.code_at(run) else {
            return Err(format!("the entry point `{name}` is no function of Hexlang"));
        };
        let run = Reader(self)
            .function(run)
            .map_err(|why| format!("the entry point `{name}` cannot be in a shader: {why}"))?;
        Ok(Entry { name, stage, modes: all, run })
    }

    fn named_part(&mut self, spot: Spot, ty: TyId, name: &str) -> Result<(Spot, TyId), String> {
        let symbol = self.interner.intern(name);
        let part = self.part_at(spot, ty, Field::Named(symbol));
        part.ok_or_else(|| format!("`core::spirv` has no `{name}` where the compiler looks for it"))
    }

    /// The place of each element of the slice that the reference at `spot` is to, with its type
    pub(crate) fn elements(&mut self, spot: Spot, ty: TyId) -> Vec<(Spot, TyId)> {
        let TyKind::Ref { to, .. } = self.types.kind(ty) else { return Vec::new() };
        let TyKind::Slice(elem) = self.types.kind(to) else { return Vec::new() };
        let size = self.layout(elem).map_or(0, |layout| layout.size);
        let (first, len) = self.behind(spot);
        (0..len).map(|index| (first.plus(index * size), elem)).collect()
    }

    /// The number and the literals of a `Mode` or a `Decoration`
    pub(crate) fn numbered(&mut self, spot: Spot, ty: TyId) -> Result<(u32, Vec<u32>), String> {
        let (number, _) = self.named_part(spot, ty, "number")?;
        let number = self.word_at(number);
        let (operands, operands_ty) = self.named_part(spot, ty, "operands")?;
        let operands = self.elements(operands, operands_ty);
        Ok((
            number,
            operands.into_iter().map(|(spot, _)| self.word_at(spot)).collect(),
        ))
    }

    /// The words of the shader with these entry points. This is the second program.
    fn write_shader(
        &mut self,
        entries: &[Entry<Function>],
        has_checks: bool,
        place: (FileId, Span),
    ) -> Result<Vec<u32>, Option<String>> {
        let mut made = Vec::with_capacity(entries.len());
        for Entry { name, stage, modes, run } in entries {
            let run = Maker(self)
                .function(run)
                .map_err(|why| Some(format!("the entry point `{name}` cannot be in a shader: {why}")))?;
            made.push(Entry {
                name: name.clone(),
                stage: *stage,
                modes: modes.clone(),
                run,
            });
        }
        let codes: Vec<Code> = made.iter().map(|entry| entry.run).collect();
        self.reach_from(&codes, place);
        if self.late_error_since(0) {
            return Err(None);
        }
        let mut module = Module::default();
        for entry in &made {
            module = self.write_entry(module, entry, has_checks).map_err(|stop| match stop {
                Stop::Reported => None,
                Stop::Mistake(what) => Some(format!("the compiler cannot make this shader: {what}")),
            })?;
        }
        Ok(module.finish())
    }

    fn write_entry(&mut self, module: Module, entry: &Entry<Code>, has_checks: bool) -> Result<Module, Stop> {
        let whole = inline::inline(self, entry.run)?;
        let mut lowered = lower::lower(self, &whole, has_checks, module)?;
        let function = lowered.module.id();
        lowered
            .module
            .entry(entry.stage, function, &entry.name, &lowered.interface);
        for (number, operands) in &entry.modes {
            lowered.module.mode(function, *number, operands);
        }
        structure::structure(lowered, function)
    }
}
