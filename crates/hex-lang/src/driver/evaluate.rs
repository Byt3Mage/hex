//! Running a program's function at compile time, with the interpreter that
//! computes constants, in place of the VM. The interpreter runs MIR and the
//! VM runs the bytecode compiled from it, so the two share only the front
//! of the compiler: a program whose results differ between them has found
//! a bug in lowering to bytecode or in one of the two.

use crate::{
    comptime::{Machine, errors::ComptimeErrorKind, memory::word},
    db::Db,
    diagnostics::Diagnostic,
    mir::instance::{Instance, Item},
    resolve::{DefKind, PackageId},
    sema::ty::{List, Prim, TyKind},
};

/// A function that ran to the end at compile time.
#[derive(Debug)]
pub struct Finished {
    /// Its result: `None` for `void`.
    pub value: Option<i64>,
    /// What it printed.
    pub output: Vec<u8>,
}

/// Why a function did not run to the end at compile time.
#[derive(Debug)]
pub struct Stopped {
    /// What stopped it, when it ran: a trap, a limit, or anything else the
    /// interpreter reports. `None` when it could not be run at all.
    pub kind: Option<ComptimeErrorKind>,
    /// The same, as a message with its place.
    pub message: String,
    /// What it printed before it stopped.
    pub output: Vec<u8>,
}

/// The result of the function `name` at the root of `package`, which takes
/// nothing and returns `void` or `int`, computed at compile time within
/// `steps` steps, and what it printed. The package must compile.
pub fn at_compile_time(db: &mut Db, package: PackageId, name: &str, steps: u64) -> Result<Finished, Stopped> {
    let refused = |message: String| Stopped { kind: None, message, output: Vec::new() };
    let items = db.package_items(package);
    let symbol = db.interner.intern(name);
    let def = items.modules[&items.root]
        .items
        .get(&symbol)
        .copied()
        .filter(|&def| db.def(def).kind == DefKind::Fn)
        .ok_or_else(|| refused(format!("no function `{name}`")))?;
    let sig = db.fn_sig(def);
    let int = match db.types.kind(sig.ret) {
        TyKind::Prim(Prim::I64) => true,
        TyKind::Prim(Prim::Void) => false,
        _ => return Err(refused(format!("`{name}` does not return `void` or `int`"))),
    };
    if !sig.params.is_empty() || !db.generics(def).params.is_empty() {
        return Err(refused(format!("`{name}` takes arguments")));
    }
    let id = db
        .instances
        .intern(Instance { item: Item::Def(def), args: List::EMPTY });
    let mut machine = Machine::new(db);
    machine.step_limit = steps;
    let result = machine.call(id, Vec::new());
    let output = std::mem::take(&mut machine.output);
    match result {
        Ok(bytes) => Ok(Finished { value: int.then(|| word(&bytes) as i64), output }),
        Err(error) => {
            let message = match error.file {
                Some(file) => super::render(db, &Diagnostic::comptime(file, error.span, error.kind.clone())),
                None => error.kind.to_string(),
            };
            Err(Stopped { kind: Some(error.kind), message, output })
        }
    }
}
