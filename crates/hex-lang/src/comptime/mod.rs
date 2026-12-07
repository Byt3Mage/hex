//! Compile-time evaluation: an interpreter for monomorphic MIR.
//!
//! The interpreter runs the same MIR the back ends compile, over memory
//! laid out exactly as `layout` describes (see `memory`), so a value has
//! the same bytes at compile time as at run time and a constant's result
//! can become static data as it is.
//!
//! - `exec` runs bodies: calls, statements and terminators, counting
//!   steps and nested calls against the machine's limits, `STEP_LIMIT`
//!   and `DEPTH_LIMIT` by default;
//! - `place` turns a place into an address;
//! - `rvalue` computes each kind of rvalue, with `arith` for the
//!   operations on numbers;
//! - `constants` gives constants their bytes: literals, strings,
//!   function values, `TypeInfo` descriptions, and the values of
//!   `const` items;
//! - `statics` turns a computed value into static data: the value and
//!   every object it reaches, with the words that hold addresses listed;
//! - `unroll` splits a computed value into the items a `comptime for`
//!   visits (`items`);
//! - `intrinsics` runs the compiler's own operations, through the table
//!   in `tables::intrinsics`.
//!
//! `const_eval` computes one `const` item, or any instance computed on its
//! own, for the query of that name; `const_in_type` reads one as an
//! integer, for a value inside a type; and `as_argument` turns a computed
//! value into a comptime argument.
//!
//! What cannot run at compile time is refused with an error that names it:
//! a `#[native]` or `#[syscall]` function other than the runtime's output
//! and float text, a raw pointer, and any intrinsic without a row in the
//! table.

mod arith;
mod constants;
pub mod errors;
mod exec;
mod intrinsics;
pub mod memory;
mod place;
mod rvalue;
pub mod statics;
pub mod tables;
mod unroll;

#[cfg(test)]
mod const_tests;
#[cfg(test)]
mod region_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod type_tests;

use std::{
    collections::{HashMap, HashSet},
    hash::BuildHasherDefault,
};

use errors::{ComptimeError, ComptimeErrorKind};
use memory::{Address, Memory, ObjectKind, ObjectTy, word};
use statics::Static;
pub use unroll::items;

use crate::{
    db::Db,
    diagnostics::Diagnostic,
    layout::{LayoutKind, Scalar},
    mir::instance::{self, InstanceId, Item},
    reflect::{InfoId, Reflection},
    resolve::{DefId, DefKind},
    sema::{
        display,
        errors::SemaErrorKind,
        items,
        poly::Poly,
        traits,
        ty::{Arg, List, TyId},
    },
    source::FileId,
    syntax::{span::Span, symbol::Symbol},
};

/// The most statements and terminators one evaluation runs.
pub const STEP_LIMIT: u64 = 10_000_000;

/// The most calls one evaluation nests.
pub const DEPTH_LIMIT: usize = 512;

/// The most bytes one evaluation allocates; asking for more traps with
/// `out_of_memory`, as running out of memory at run time does.
pub const MEMORY_LIMIT: u64 = 256 << 20;

/// A function value: the body it calls, and whether that body is a
/// closure's, which takes a reference to the closure first. Only closures
/// without captures become function values, so any address will do for
/// that reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Function {
    instance: InstanceId,
    closure: bool,
}

/// Why a constant has no value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstError {
    /// Evaluating it failed with this diagnostic, which the constant
    /// reports.
    Error(Diagnostic),
    /// It needs code with errors of its own, reported where they are.
    Reported,
    /// It was asked for while it was being computed: its value depends on
    /// itself. The evaluation that closed the loop reports it.
    Cycle,
}

/// The value of a constant, or why it has none.
pub type ConstResult = Result<Static, ConstError>;

/// The Fx hash, for the per-call lookups by instance, which see the same
/// few keys over and over.
type Fx = BuildHasherDefault<crate::sema::intern::FxHasher>;

/// One evaluation's memory and everything built in it.
pub struct Machine<'db> {
    db: &'db mut Db,
    pub memory: Memory,
    /// Function values: the value of entry `i` is `i + 1`, so 0 is never
    /// a function.
    functions: Vec<Function>,
    function_ids: HashMap<Function, u64>,
    strings: HashMap<Symbol, Address>,
    /// The constants loaded into memory, by instance.
    loaded: HashMap<InstanceId, Address>,
    /// The instances `refuse_unchecked` let run. The queries active while
    /// the machine runs do not change, so neither does its answer.
    runnable: HashSet<InstanceId, Fx>,
    /// The plan of each instance called so far.
    plans: HashMap<InstanceId, std::rc::Rc<exec::Plan>, Fx>,
    vtables: HashMap<(TyId, TyId), Address>,
    reflection: Reflection,
    infos: HashMap<InfoId, Address>,
    /// A static object with no bytes, whose address empty slices and
    /// strings use: a reference is never 0, which is `null`.
    empty: Address,
    steps: u64,
    depth: usize,
    /// The limits this evaluation runs under: `STEP_LIMIT` and
    /// `DEPTH_LIMIT` unless set otherwise.
    pub step_limit: u64,
    pub depth_limit: usize,
    /// The file and span of the statement running, for errors.
    at: (Option<FileId>, Span),
    /// What the program wrote to the output, as `@print` does.
    pub output: Vec<u8>,
}

impl<'db> Machine<'db> {
    pub fn new(db: &'db mut Db) -> Machine<'db> {
        let mut memory = Memory::default();
        let empty = Address::new(memory.alloc(0, ObjectKind::Static, ObjectTy::Bytes), 0);
        Machine {
            db,
            memory,
            functions: Vec::new(),
            function_ids: HashMap::new(),
            strings: HashMap::new(),
            loaded: HashMap::new(),
            runnable: HashSet::default(),
            plans: HashMap::default(),
            vtables: HashMap::new(),
            reflection: Reflection::default(),
            infos: HashMap::new(),
            empty,
            steps: 0,
            depth: 0,
            step_limit: STEP_LIMIT,
            depth_limit: DEPTH_LIMIT,
            at: (None, Span::default()),
            output: Vec::new(),
        }
    }

    /// Calls `instance` with `args`, each the bytes of one argument, and
    /// gives the bytes of its result.
    pub fn call(&mut self, instance: InstanceId, args: Vec<Vec<u8>>) -> Result<Vec<u8>, ComptimeError> {
        self.run(instance, args)
    }

    /// An error of this kind at the statement running.
    fn fail<T>(&self, kind: ComptimeErrorKind) -> Result<T, ComptimeError> {
        Err(ComptimeError { kind, file: self.at.0, span: self.at.1 })
    }

    /// The size in bytes of a value of `ty`.
    fn size(&mut self, ty: TyId) -> u64 {
        self.db.layout(ty).size
    }
}

/// Computes the instance `id`, for `Db::const_eval`: a `const` item, a
/// function without run-time parameters, such as a type function applied
/// to its comptime arguments, or an expression computed on its own, such
/// as a comptime argument.
pub fn const_eval(db: &mut Db, id: InstanceId) -> ConstResult {
    let instance = db.instances.get(id);
    // Its type, and where an error that has no place of its own is shown.
    let (ty, name_file, name_span) = match instance.item {
        Item::Def(def) => {
            let ty = match db.def(def).kind {
                DefKind::Fn => instance::signature(db, id).1,
                _ => {
                    let Some(declared) = db.const_type(def) else { return Err(ConstError::Reported) };
                    let subst = instance::subst(db, &instance);
                    subst.ty(db, declared)
                }
            };
            (ty, db.def(def).file, db.def(def).name_span)
        }
        Item::Comptime(key) => {
            let ty = instance::signature(db, id).1;
            let file = db.def(key.owner).file;
            (ty, file, db.file_ast(file).ast[key.expr].span)
        }
        _ => unreachable!("only items and comptime expressions are computed on their own"),
    };
    let cycles = db.cycles_seen();
    let result = {
        let mut machine = Machine::new(db);
        machine.run(id, Vec::new()).map(|bytes| machine.extract(&bytes, ty))
    };
    let error = |kind, file: Option<FileId>, span| {
        let (file, span) = match file {
            Some(file) => (file, span),
            None => (name_file, name_span),
        };
        Err(ConstError::Error(Diagnostic::comptime(file, span, kind)))
    };
    match result {
        Err(e) if e.kind == ComptimeErrorKind::Broken => Err(ConstError::Reported),
        Err(e) => error(e.kind, e.file, e.span),
        // A query that met a cycle on the way gave a stand-in result, so
        // the value cannot be trusted: some item it needed depends on it.
        Ok(_) if db.cycles_seen() != cycles => error(ComptimeErrorKind::ConstCycle, None, name_span),
        Ok(None) => error(ComptimeErrorKind::MutableInConstant, None, name_span),
        Ok(Some(value)) => Ok(value),
    }
}

/// A type computed at compile time, for use where a type is written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeValue {
    Type(TyId),
    /// The computation failed. The diagnostic, if any, belongs where the
    /// type is written; `None` when it is reported elsewhere.
    Failed(Option<Diagnostic>),
    /// The type depends on itself.
    Cycle,
}

/// The type the instance `id` gives: a type function applied to its
/// comptime arguments, or a constant of type `type`.
pub fn type_value(db: &mut Db, id: InstanceId) -> TypeValue {
    let computed = db.const_eval(id);
    match &*computed {
        Ok(value) => {
            let ty = TyId::from_index(word(&value.objects[0].bytes) as u32);
            match unmet_bound(db, id, ty) {
                Some(diagnostic) => TypeValue::Failed(Some(diagnostic)),
                None => TypeValue::Type(ty),
            }
        }
        Err(ConstError::Error(diagnostic)) => TypeValue::Failed(Some(diagnostic.clone())),
        Err(ConstError::Cycle) => TypeValue::Cycle,
        Err(ConstError::Reported) => TypeValue::Failed(None),
    }
}

/// The first bound of the declared type of the instance `id`, a type
/// function or constant whose value `ty` was computed, that `ty` does not
/// satisfy, as an error at the item's name. A type written directly as the
/// value was checked against the bounds with the item's body.
fn unmet_bound(db: &mut Db, id: InstanceId, ty: TyId) -> Option<Diagnostic> {
    let instance = db.instances.get(id);
    let Item::Def(def) = instance.item else { return None };
    let bounds = items::call_bounds(db, def, instance.args);
    for i in 0..bounds.len() {
        let bound = db.types.trait_ref(db.types.at(bounds, i));
        if traits::satisfies(db, bound, ty) == Some(false) {
            let (shown, bound) = (display::show(db, ty), display::show_trait(db, bound));
            let kind = SemaErrorKind::Unsatisfied { ty: shown, bound };
            let (file, span) = (db.def(def).file, db.def(def).name_span);
            return Some(Diagnostic::sema(file, span, kind));
        }
    }
    None
}

/// The type the type function `def` gives for `args`, once no argument
/// depends on a generic parameter; `None` while one does. This runs when a
/// substitution makes a `TyKind::Call` concrete. A failure gives the error
/// type, and its diagnostic is kept with the database
/// (`Db::late_diagnostics`), since no item is being checked to hold it.
pub fn type_call(db: &mut Db, def: DefId, args: List<Arg>) -> Option<TyId> {
    let generic = db.types.list(args).iter().any(|&arg| match arg {
        Arg::Ty(ty) => db.types.mentions_params(ty),
        Arg::Value(value) => db.types.poly(value).mentions(&|_| true),
    });
    if generic {
        return None;
    }
    let id = db.instances.intern(instance::Instance { item: Item::Def(def), args });
    Some(match type_value(db, id) {
        TypeValue::Type(ty) => ty,
        TypeValue::Failed(Some(diagnostic)) => {
            db.late_diagnostic(diagnostic);
            TyId::ERROR
        }
        TypeValue::Failed(None) => TyId::ERROR,
        TypeValue::Cycle => {
            let span = db.def(def).name_span;
            let file = db.def(def).file;
            db.late_diagnostic(Diagnostic::comptime(file, span, ComptimeErrorKind::ConstCycle));
            TyId::ERROR
        }
    })
}

/// A computed value as a comptime argument holds it: an integer, `bool`,
/// `char` or plain enum as its number, sign-extended by its type, and any
/// other value as static data, compared by what it holds.
pub fn as_argument(db: &mut Db, value: Static) -> Poly {
    if !items::is_scalar(db, value.ty) {
        return Poly::static_value(db.statics.intern(value));
    }
    let bits = word(&value.objects[0].bytes);
    let number = match &db.layout(value.ty).kind {
        LayoutKind::Scalar(Scalar::Int { bytes, signed: true }) => arith::sign_extend(bits, u64::from(*bytes)),
        _ => bits as i64,
    };
    Poly::constant(number)
}

/// A constant used as a value inside a type, as in `[u8; SIZE]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InType {
    /// Its value, as a type argument holds it: integers sign-extended by
    /// their type, `bool`, `char` and enums as their bits.
    Value(i64),
    /// It has no value; the reason is reported with the constant.
    Failed,
    /// Its type is not an integer, `bool`, `char` or plain enum, the only
    /// values a type can hold.
    NotScalar,
    /// It depends on generic parameters, so it has no value of its own.
    Generic,
}

/// The value of the constant `def` for use inside a type.
pub fn const_in_type(db: &mut Db, def: DefId) -> InType {
    if !items::identity_args(db, def).is_empty() {
        return InType::Generic;
    }
    let Some(ty) = db.const_type(def) else { return InType::Failed };
    let layout = db.layout(ty);
    let signed = match &layout.kind {
        LayoutKind::Scalar(Scalar::Int { bytes, signed: true }) => Some(u64::from(*bytes)),
        LayoutKind::Scalar(Scalar::Int { .. } | Scalar::Bool | Scalar::Char) => None,
        _ => return InType::NotScalar,
    };
    let id = db
        .instances
        .intern(instance::Instance { item: Item::Def(def), args: List::EMPTY });
    match &*db.const_eval(id) {
        Ok(value) => {
            let bits = word(&value.objects[0].bytes);
            InType::Value(match signed {
                Some(bytes) => arith::sign_extend(bits, bytes),
                None => bits as i64,
            })
        }
        Err(_) => InType::Failed,
    }
}
