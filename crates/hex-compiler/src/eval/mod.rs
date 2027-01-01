//! Runs code at compile time (spec 7.6, 10.25). It makes small instructions of the MIR
//! of instances, so it runs the program that a back end compiles, under the
//! abstract machine of spec 10.21: every use of memory is checked, and what is
//! undefined behaviour at run time is an error here.
//!
//! - `mod`: what is computed, and what is kept of it.
//! - `pointer`: pointers, and what they are to.
//! - `bytes`: bytes that know whether they have a value or are of a pointer.
//! - `memory`: the stack, the heap, and static data, made of those.
//! - `info`: what the interpreter needs to know of each type.
//! - `code`: the instructions that a body becomes.
//! - `homes`: which locals live in registers, and which in memory.
//! - `lower`: makes the instructions of a body from its MIR.
//! - `run`: runs them, one call inside another.
//! - `ops`: arithmetic and conversions.
//! - `values`: reads and writes of values through pointers.
//! - `intrinsics`: what `core` does through a builtin.
//! - `macros`: what `core::macros` does.
//! - `keep`: the checks of a finished value, which is then static data.
//! - `put`: values that the compiler writes itself.
//! - `read`: what the compiler reads of a finished value.
//! - `errors`: the messages.
//! - `show`: a value as text, for tests.
//!
//! # What is not checked
//!
//! The aliasing model (spec 10.25.4). Everything else in 10.21.15 that can
//! happen here is found where it happens.

mod bytes;
mod code;
mod errors;
mod homes;
pub(crate) mod info;
mod intrinsics;
mod keep;
mod lanes;
mod later;
mod lower;
mod macros;
mod memory;
mod ops;
mod pointer;
mod put;
mod read;
mod run;
mod same;
#[cfg(test)]
mod show;
#[cfg(test)]
mod tests;
mod types;
mod values;

use std::rc::Rc;

use hex_syntax::{fx::HashMap, list::List, span::Span, symbol::Symbol};

pub use errors::{EvalErrorKind, Undefined, Why};
pub use memory::Data;
pub use pointer::{CodeId, DataId, Pointer, To, Vtable, VtableId};
pub(crate) use read::Spot;

use crate::{
    bodies::tree::FnRef,
    db::Db,
    diagnostics::{Diagnostic, DiagnosticKind},
    mir::instance::{Code, Target},
    resolve::{DefId, DefKind},
    source::FileId,
    types::{intern::Interner, ty::TyId, value::Place},
};
use code::Compiled;
use info::Info;
use later::Applied;
use memory::Memory;
use run::Machine;

/// How much one evaluation may take (spec 12.5.2).
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub steps: u64,
    pub calls: usize,
    pub bytes: usize,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits { steps: 10_000_000, calls: 512, bytes: 256 << 20 }
    }
}

/// What was computed so far, and what is known of the code that did.
pub(crate) struct Eval {
    pub limits: Limits,
    memory: Memory,
    /// The value that each constant, static, and `comptime` expression has.
    /// `None` for one with an error.
    values: HashMap<Code, Option<DataId>>,
    /// The values being computed, outermost first.
    running: Vec<Code>,
    /// The bytes of each string literal. The second is whether a zero ends them.
    texts: HashMap<(Symbol, bool), DataId>,
    /// What stands for all values that are the same, by the key of each (`same`).
    same: HashMap<Box<[u64]>, DataId>,
    /// The type of each of those.
    arguments: HashMap<DataId, TyId>,
    codes: Interner<Code>,
    vtables: Interner<Vtable>,
    infos: HashMap<TyId, Rc<Info>>,
    /// The code that ran so far, and the number of each.
    compiled: Vec<Rc<Compiled>>,
    numbers: HashMap<Code, u32>,
    /// The method that each type has for one called through a trait object.
    dynamic: HashMap<(FnRef, TyId), Target>,
    /// What each call gives or runs whose arguments the code computed (`later`).
    applied: HashMap<FnRef, Applied>,
}

impl Eval {
    /// Nothing yet, for a program for `target`
    pub fn for_target(target: crate::target::Target) -> Eval {
        Eval {
            limits: Limits::default(),
            memory: Memory::for_pointers(target.word_bytes() as usize),
            values: HashMap::default(),
            running: Vec::new(),
            texts: HashMap::default(),
            same: HashMap::default(),
            arguments: HashMap::default(),
            codes: Interner::default(),
            vtables: Interner::default(),
            infos: HashMap::default(),
            compiled: Vec::new(),
            numbers: HashMap::default(),
            dynamic: HashMap::default(),
            applied: HashMap::default(),
        }
    }
}

/// Why an evaluation has no value.
#[derive(Debug)]
pub(crate) enum Stop {
    Why(Why),
    /// Something it needs has an error, which is reported there.
    Failed,
}

impl From<Why> for Stop {
    fn from(why: Why) -> Stop {
        Stop::Why(why)
    }
}

impl From<Undefined> for Stop {
    fn from(what: Undefined) -> Stop {
        Stop::Why(what.into())
    }
}

pub(crate) type Run<T> = Result<T, Stop>;

impl Db {
    /// Changes how much each evaluation from here on may take.
    #[cfg(test)]
    pub fn set_limits(&mut self, limits: Limits) {
        self.eval.limits = limits;
    }

    /// The data that `id` names.
    pub fn data(&self, id: DataId) -> Data<'_> {
        self.eval.memory.data(id)
    }

    /// The function that a pointer points at.
    pub fn code(&self, id: CodeId) -> Code {
        *self.eval.codes.get(id.0)
    }

    pub fn vtable(&self, id: VtableId) -> Vtable {
        *self.eval.vtables.get(id.0)
    }

    pub(crate) fn pointer_to_code(&mut self, code: Code) -> Pointer {
        Pointer::to(To::Fn(CodeId(self.eval.codes.intern(code))))
    }

    fn pointer_to_vtable(&mut self, vtable: Vtable) -> Pointer {
        Pointer::to(To::Vtable(VtableId(self.eval.vtables.intern(vtable))))
    }

    /// The value that `code`, which has no parameters, gives. It is computed
    /// once. `None` when it has an error, which is reported.
    pub fn value_of(&mut self, code: Code) -> Option<DataId> {
        if let Some(&known) = self.eval.values.get(&code) {
            return known;
        }
        if self.eval.running.contains(&code) {
            let why = Why::Cycle(self.show_code(code));
            self.report_why(code, why, None);
            return None;
        }
        self.eval.running.push(code);
        let limit = self.eval.limits.bytes;
        let before = self.eval.memory.begin(limit);
        let mut machine = Machine::new(self);
        let found = machine.value(code);
        let at = machine.at();
        self.eval.memory.finish(before);
        self.eval.running.pop();
        let found = match found {
            Ok(id) => Some(id),
            Err(Stop::Failed) => None,
            Err(Stop::Why(why)) => {
                self.report_why(code, why, at);
                None
            }
        };
        self.eval.values.insert(code, found);
        found
    }

    /// Makes `id` the value that `code` gives.
    pub(crate) fn set_value_of(&mut self, code: Code, id: DataId) {
        self.eval.values.insert(code, Some(id));
    }

    /// The value of the constant or static `def`, which has no parameters.
    pub fn const_data(&mut self, def: DefId) -> Option<DataId> {
        self.value_of(Code::Fn(FnRef { def, args: List::EMPTY }))
    }

    /// Reports why `code` has no value: where its evaluation was, as
    /// `Machine::at` gives it, or where it is declared.
    fn report_why(&mut self, code: Code, why: Why, at: Option<(FileId, Span, bool)>) {
        let (file, span, is_own) = at.unwrap_or_else(|| {
            let (file, span) = self.place_of_code(code);
            (file, span, true)
        });
        let call = self.def_of(code).and_then(|def| self.call_of(def));
        let within = match &call {
            Some((name, ..)) => Some(name.clone()),
            None => (!is_own).then(|| self.show_code(code)),
        };
        let kind = DiagnosticKind::Eval(EvalErrorKind { why, within });
        self.late(Diagnostic { file, span, kind });
        if let Some((_, file, span)) = call {
            self.note(file, span, "this is the call".to_string());
            return;
        }
        // No name tells where a value is that a body needs while it is checked.
        if let Some(def) = self.def_of(code).filter(|&def| !is_own && self.is_made_value(def)) {
            let (file, span) = (self.def(def).file, self.def_span(def));
            let Place(core, nowhere) = self.place_of(None);
            if (file, span) != (core, nowhere) {
                self.note(file, span, "this is computed here".to_string());
                self.note_value(file);
            }
        }
    }

    /// Where the declaration that `code` is in is.
    fn place_of_code(&mut self, code: Code) -> (FileId, Span) {
        let def = self.def_of(code).unwrap_or_else(|| self.package_items(Db::CORE).root);
        (self.def(def).file, self.def_span(def))
    }

    /// The declaration that the code is written in. `None` for what the compiler
    /// wrote.
    pub(crate) fn def_of(&self, code: Code) -> Option<DefId> {
        match code {
            Code::Fn(of) | Code::Computed { of, .. } => Some(of.def),
            Code::Closure { id, .. } => Some(self.closures[id.0 as usize].def),
            Code::Glue(_) => None,
        }
    }

    /// The function that `code` is written in, with its arguments.
    pub(crate) fn function_of(&self, code: Code) -> Option<FnRef> {
        match code {
            Code::Fn(of) | Code::Computed { of, .. } => Some(of),
            Code::Closure { id, args } => Some(FnRef { def: self.closures[id.0 as usize].def, args }),
            Code::Glue(_) => None,
        }
    }

    /// Computes every value that is written in `def` and depends on no
    /// parameter: that of a constant or static, and each `comptime` expression.
    pub(crate) fn compute_all(&mut self, def: DefId) {
        if !self.member_args(def).is_empty() {
            return;
        }
        let of = FnRef { def, args: List::EMPTY };
        if matches!(self.def(def).kind, DefKind::Const | DefKind::Static) && self.mir(def).body.is_some() {
            self.value_of(Code::Fn(of));
        }
        for index in 0..self.mir(def).computed.len() {
            self.value_of(Code::Computed { of, index: index as u32 });
        }
    }

    /// The bytes of a string literal, which a zero ends for a C string.
    fn text_data(&mut self, text: Symbol, is_c: bool) -> DataId {
        if let Some(&id) = self.eval.texts.get(&(text, is_c)) {
            return id;
        }
        let mut bytes = self.text(text).as_bytes().to_vec();
        if is_c {
            bytes.push(0);
        }
        let id = self.eval.memory.new_bytes(&bytes);
        self.eval.texts.insert((text, is_c), id);
        id
    }
}
