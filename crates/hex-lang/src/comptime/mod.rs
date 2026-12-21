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
//!   function values, `TypeInfo` descriptions, `Layout`s, `TypeId`s, and
//!   the values of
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

pub(crate) mod arith;
mod constants;
pub mod errors;
mod exec;
mod intrinsics;
pub mod memory;
mod place;
mod reify;
mod rvalue;
pub mod statics;
pub mod tables;
mod unroll;

#[cfg(test)]
mod tests;

use crate::{diagnostics::Reported, fx::HashMap};
use std::rc::Rc;

use errors::{ComptimeError, ComptimeErrorKind};
use memory::{Address, Fault, Memory, ObjectId, ObjectKind, ObjectTy};
use statics::Static;
pub use unroll::{NoItems, items};

use crate::{
    db::Db,
    diagnostics::Diagnostic,
    layout::{LayoutKind, Scalar},
    mir::{
        instance::{self, InstanceId, Item},
        vtable::Word,
    },
    resolve::{DefId, DefKind},
    sema::{
        display,
        errors::SemaErrorKind,
        items,
        poly::Poly,
        tables::traps::Trap,
        traits,
        ty::{Arg, List, NotConcrete, TyId},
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
    Reported(Reported),
    /// It was asked for while it was being computed: its value depends on
    /// itself. The evaluation that closed the loop reports it.
    Cycle,
}

/// The value of a constant, or why it has none.
pub type ConstResult = Result<Static, ConstError>;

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
    /// The plan of each instance called so far, made once it was checked
    /// (`exec::Machine::plan`). The queries active while the machine runs
    /// do not change, so neither does that check's answer.
    plans: HashMap<InstanceId, std::rc::Rc<exec::Plan>>,
    vtables: HashMap<(TyId, TyId), Address>,
    /// The bytes of each `TypeInfo` built so far, by type and the module
    /// that asked: the objects its slices point at are built once.
    infos: HashMap<(TyId, DefId), Vec<u8>>,
    /// The bytes of each `&[Decl]` built so far, by what it lists from and
    /// the module that asked.
    decl_lists: HashMap<(crate::reflect::Source, DefId), Vec<u8>>,
    /// The address of `Memory::EMPTY`, which empty slices and strings use.
    empty: Address,
    steps: u64,
    depth: usize,
    /// The limits this evaluation runs under: `STEP_LIMIT` and
    /// `DEPTH_LIMIT` unless set otherwise.
    pub step_limit: u64,
    pub depth_limit: usize,
    /// The file and span of the statement running, for errors.
    at: (Option<FileId>, Span),
    /// Whether the body running is `core`'s, and the statement of the
    /// innermost body running that is not, if any: an error met in `core`'s
    /// code, such as a trap in `List`'s indexing or a limit reached in
    /// `push`, is reported where the program's own code led to it.
    in_core: bool,
    user_at: (Option<FileId>, Span),
    /// What the program wrote to the output, as `@print` does.
    pub output: Vec<u8>,
}

impl<'db> Machine<'db> {
    pub fn new(db: &'db mut Db) -> Machine<'db> {
        Machine {
            db,
            memory: Memory::default(),
            functions: Vec::new(),
            function_ids: HashMap::default(),
            strings: HashMap::default(),
            loaded: HashMap::default(),
            plans: HashMap::default(),
            vtables: HashMap::default(),
            infos: HashMap::default(),
            decl_lists: HashMap::default(),
            empty: Address::new(Memory::EMPTY, 0),
            steps: 0,
            depth: 0,
            step_limit: STEP_LIMIT,
            depth_limit: DEPTH_LIMIT,
            at: (None, Span::default()),
            in_core: false,
            user_at: (None, Span::default()),
            output: Vec::new(),
        }
    }

    /// Calls `instance` with `args`, each the bytes of one argument, and
    /// gives the bytes of its result.
    pub fn call(&mut self, instance: InstanceId, args: Vec<Vec<u8>>) -> Result<Vec<u8>, ComptimeError> {
        self.run(instance, args)
    }

    /// An error of this kind at the statement running, or, inside `core`,
    /// at the program's own statement that led there.
    fn fail<T>(&self, kind: ComptimeErrorKind) -> Result<T, ComptimeError> {
        let (file, span) = match self.in_core {
            true => self.user_at,
            false => self.at,
        };
        Err(ComptimeError { kind, file, span })
    }

    /// Stops with an internal error at the statement running: a state the
    /// compiler believes cannot happen. The database keeps it, so it stops
    /// the compile wherever this evaluation was asked for.
    fn internal<T>(&mut self, what: &'static str) -> Result<T, ComptimeError> {
        let at = self.at.0.map(|file| (file, self.at.1));
        let reported = self.db.internal_error(Diagnostic::internal(at, what));
        self.fail(ComptimeErrorKind::Internal { what, reported })
    }

    /// The size in bytes of a value of `ty`.
    fn size(&mut self, ty: TyId) -> u64 {
        self.db.layout(ty).size
    }

    /// The `len` bytes at `at`. Memory refuses an access outside the
    /// objects, which no checked program makes (see `memory`).
    fn read(&mut self, at: Address, len: u64) -> Result<Vec<u8>, ComptimeError> {
        match self.memory.read(at, len) {
            Ok(bytes) => Ok(bytes.to_vec()),
            Err(Fault) => self.internal(FAULT),
        }
    }

    /// The word of `len` bytes, at most 8, at `at`.
    fn read_word(&mut self, at: Address, len: u64) -> Result<u64, ComptimeError> {
        match self.memory.read_word(at, len) {
            Ok(value) => Ok(value),
            Err(Fault) => self.internal(FAULT),
        }
    }

    fn write(&mut self, at: Address, bytes: &[u8]) -> Result<(), ComptimeError> {
        match self.memory.write(at, bytes) {
            Ok(()) => Ok(()),
            Err(Fault) => self.internal(FAULT),
        }
    }

    fn write_word(&mut self, at: Address, len: u64, value: u64) -> Result<(), ComptimeError> {
        match self.memory.write_word(at, len, value) {
            Ok(()) => Ok(()),
            Err(Fault) => self.internal(FAULT),
        }
    }

    /// A new object of `size` zero bytes, or the out-of-memory trap when it
    /// would take the evaluation past `MEMORY_LIMIT`.
    fn alloc(&mut self, size: u64, kind: ObjectKind, ty: ObjectTy) -> Result<ObjectId, ComptimeError> {
        match self.memory.alloc(size, kind, ty) {
            Some(id) => Ok(id),
            None => self.fail(ComptimeErrorKind::Trap(Trap::OutOfMemory)),
        }
    }

    /// The concrete type, the `any` type and the words of the vtable at
    /// `at`. Every vtable address a checked program holds was made by
    /// `vtable` (see `memory`).
    fn vtable_at(&mut self, at: Address) -> Result<(TyId, TyId, Box<[Word]>), ComptimeError> {
        let found = at
            .object()
            .and_then(|object| self.memory.object(object))
            .map(|object| &object.kind);
        match found {
            Some(ObjectKind::Vtable { ty, any, words }) => Ok((*ty, *any, words.clone())),
            _ => self.internal(FAULT),
        }
    }

    /// The function a function value `id` names. Every function value a
    /// checked program holds was made by `function` (see `memory`).
    fn function_of(&mut self, id: u64) -> Result<Function, ComptimeError> {
        let found = id
            .checked_sub(1)
            .and_then(|index| usize::try_from(index).ok())
            .and_then(|index| self.functions.get(index).copied());
        match found {
            Some(function) => Ok(function),
            None => self.internal(FAULT),
        }
    }

    /// `value`, or an internal error when it is `None`, which a body
    /// `mir::verify` passed never gives: the caller names the property it
    /// relies on.
    fn verified<T>(&mut self, value: Option<T>) -> Result<T, ComptimeError> {
        match value {
            Some(value) => Ok(value),
            None => self.internal(UNVERIFIED),
        }
    }
}

/// An access memory refused (see `memory`).
const FAULT: &str = "compile-time code reaches memory outside the objects it holds";

/// A property of a body that `mir::verify` checks before the body runs
/// (`Db::checked_body`) does not hold.
const UNVERIFIED: &str = "compile-time code breaks an invariant of MIR that was checked";

/// The value of `item` with `args`, computed once and kept by
/// `Db::const_eval`. Arguments holding the error type give `Reported`,
/// since their error is reported already; arguments that are not known
/// yet are a compiler bug, since every caller asks only once they are,
/// and give an internal error.
pub fn evaluate(db: &mut Db, item: Item, args: List<Arg>) -> Rc<ConstResult> {
    match instance::Instance::new(db, item, args) {
        Ok(instance) => {
            let id = db.instances.intern(instance);
            db.const_eval(id)
        }
        Err(NotConcrete::Erroneous(reported)) => Rc::new(Err(ConstError::Reported(reported))),
        Err(NotConcrete::Open) => {
            let at = instance::item_at(db, item);
            let error = Diagnostic::internal(at, "a value is computed before its generic arguments are known");
            Rc::new(Err(ConstError::Reported(db.internal_error(error))))
        }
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
                    // No type yet means the constant's type is being worked
                    // out further up: its value needs itself.
                    let Some(declared) = db.const_type(def) else { return Err(ConstError::Cycle) };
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
        Item::Closure(_) | Item::Glue(..) => {
            let at = instance::item_at(db, instance.item);
            let reported = db.internal_error(Diagnostic::internal(
                at,
                "a closure or glue body is computed on its own",
            ));
            return Err(ConstError::Reported(reported));
        }
    };
    let cycles = db.cycles_seen();
    let result = {
        let mut machine = Machine::new(db);
        machine
            .run(id, Vec::new())
            .and_then(|bytes| machine.extract(&bytes, ty))
    };
    let error = |kind, file: Option<FileId>, span| {
        let (file, span) = match file {
            Some(file) => (file, span),
            None => (name_file, name_span),
        };
        Err(ConstError::Error(Diagnostic::comptime(file, span, kind)))
    };
    match result {
        // Reported where it is, or kept with the database as an internal
        // error.
        Err(ComptimeError {
            kind: ComptimeErrorKind::Broken(reported) | ComptimeErrorKind::Internal { reported, .. },
            ..
        }) => Err(ConstError::Reported(reported)),
        Err(e) => error(e.kind, e.file, e.span),
        // A query that met a cycle on the way gave a stand-in result, so
        // the value cannot be trusted: some item it needed depends on it.
        Ok(_) if db.cycles_seen() != cycles => error(ComptimeErrorKind::ConstCycle, None, name_span),
        Ok(None) => {
            let ty = crate::sema::display::show(db, ty);
            error(ComptimeErrorKind::MutableInConstant { ty }, None, name_span)
        }
        Ok(Some(value)) => Ok(value),
    }
}

/// A type computed at compile time, for use where a type is written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeValue {
    Type(TyId),
    /// The computation failed with this diagnostic, which belongs where
    /// the type is written.
    Failed(Diagnostic),
    /// The computation needed code whose errors are reported where they
    /// are.
    Reported(Reported),
    /// The type depends on itself.
    Cycle,
}

/// The type the instance `id` gives: a type function applied to its
/// comptime arguments, or a constant of type `type`.
pub fn type_value(db: &mut Db, id: InstanceId) -> TypeValue {
    let computed = db.const_eval(id);
    match &*computed {
        Ok(value) => {
            // A `type` value is only ever made by `Const::Type`, from a
            // type the compiler has (see `memory`).
            let Some(ty) = u32::try_from(value.bits()).ok().and_then(|index| db.types.ty_at(index)) else {
                let at = instance::item_at(db, db.instances.get(id).item);
                let what = "a computed `type` value names no type";
                return TypeValue::Reported(db.internal_error(Diagnostic::internal(at, what)));
            };
            match unmet_bound(db, id, ty) {
                Some(diagnostic) => TypeValue::Failed(diagnostic),
                None => TypeValue::Type(ty),
            }
        }
        Err(ConstError::Error(diagnostic)) => TypeValue::Failed(diagnostic.clone()),
        Err(ConstError::Cycle) => TypeValue::Cycle,
        Err(ConstError::Reported(reported)) => TypeValue::Reported(*reported),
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
/// (`Db::late_diagnostic`), since no item is being checked to hold it.
pub fn type_call(db: &mut Db, def: DefId, args: List<Arg>) -> Option<TyId> {
    let id = match instance::Instance::new(db, Item::Def(def), args) {
        Ok(instance) => db.instances.intern(instance),
        Err(NotConcrete::Open) => return None,
        Err(NotConcrete::Erroneous(reported)) => return Some(db.types.error(reported)),
    };
    let reported = match type_value(db, id) {
        TypeValue::Type(ty) => return Some(ty),
        TypeValue::Failed(diagnostic) => db.late_diagnostic(diagnostic),
        TypeValue::Reported(reported) => reported,
        TypeValue::Cycle => {
            let span = db.def(def).name_span;
            let file = db.def(def).file;
            db.late_diagnostic(Diagnostic::comptime(file, span, ComptimeErrorKind::ConstCycle))
        }
    };
    Some(db.types.error(reported))
}

/// A computed value as a comptime argument holds it: an integer, `bool`,
/// `char` or plain enum as its exact number (see `scalar_number`), and any
/// other value as static data, compared by what it holds.
pub fn as_argument(db: &mut Db, value: Static) -> Poly {
    if !items::is_scalar(db, value.ty) {
        return Poly::static_value(db.statics.intern(value));
    }
    let number = scalar_number(db, value.ty, value.bits());
    Poly::constant(number)
}

/// The exact number the bits `bits` of a scalar of type `ty` stand for:
/// a signed integer sign-extended by its size, and an unsigned integer,
/// `bool`, `char` or enum backed by one as the bits are.
pub fn scalar_number(db: &mut Db, ty: TyId, bits: u64) -> i128 {
    match &db.layout(ty).kind {
        LayoutKind::Scalar(Scalar::Int { bytes, signed: true }) => {
            i128::from(arith::sign_extend(bits, u64::from(*bytes)))
        }
        _ => i128::from(bits),
    }
}

/// A constant used as a value inside a type, as in `[u8; SIZE]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InType {
    /// Its value, exactly, as a type argument holds it (see
    /// `scalar_number`).
    Value(i128),
    /// It has no value, for the reason this proof says is reported.
    Failed(Reported),
    /// Its type is being worked out further up: its value needs itself.
    Cycle,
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
    let Some(ty) = db.const_type(def) else { return InType::Cycle };
    if let Some(reported) = Reported::carried(&db.types, ty) {
        return InType::Failed(reported);
    }
    let layout = db.layout(ty);
    if !matches!(
        &layout.kind,
        LayoutKind::Scalar(Scalar::Int { .. } | Scalar::Bool | Scalar::Char)
    ) {
        return InType::NotScalar;
    }
    let id = db.instances.intern(instance::Instance::plain(def));
    match &*db.const_eval(id) {
        Ok(value) => InType::Value(scalar_number(db, ty, value.bits())),
        Err(ConstError::Error(diagnostic)) => InType::Failed(db.late_diagnostic(diagnostic.clone())),
        Err(ConstError::Reported(reported)) => InType::Failed(*reported),
        Err(ConstError::Cycle) => InType::Cycle,
    }
}
