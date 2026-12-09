//! Running a program's function at compile time, with the interpreter that
//! computes constants, in place of the VM. The interpreter runs MIR and the
//! VM runs the bytecode compiled from it, so the two share only the front
//! of the compiler: a program whose results differ between them has found
//! a bug in lowering to bytecode or in one of the two.

use crate::{
    comptime::{
        Machine,
        errors::ComptimeErrorKind,
        memory::{bytes_of, word},
    },
    db::Db,
    diagnostics::Diagnostic,
    mir::instance::Instance,
    resolve::{DefId, DefKind, PackageId},
    sema::ty::{Prim, TyId, TyKind},
};

/// A function that ran to the end at compile time.
#[derive(Debug)]
pub struct Finished {
    /// Its result, as its layout holds it in memory; empty for `void`.
    pub bytes: Vec<u8>,
    /// Its result as an integer when it is a scalar one: an integer type,
    /// `bool`, `char`, or a plain enum, sign-extended when signed. `None`
    /// for any other type, `void` included.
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

/// The function at `path` in `package`, such as `main` or
/// `physics::step`, run at compile time within `steps` steps with `args`,
/// one word per parameter, and what it printed. Every parameter must be a
/// scalar (an integer, `bool`, `char`, float, or plain enum), passed as its
/// bits in the low bytes of its word; the result may be of any type. The
/// function must not be generic, and the package must compile.
pub fn at_compile_time(
    db: &mut Db,
    package: PackageId,
    path: &str,
    args: &[u64],
    steps: u64,
) -> Result<Finished, Stopped> {
    let refused = |message: String| Stopped { kind: None, message, output: Vec::new() };
    let def = function(db, package, path).ok_or_else(|| refused(format!("no function `{path}`")))?;
    if !crate::sema::items::identity_args(db, def).is_empty() {
        return Err(refused(format!("`{path}` is generic")));
    }
    let sig = db.fn_sig(def);
    if sig.params.len() != args.len() {
        return Err(refused(format!(
            "`{path}` takes {} arguments, not {}",
            sig.params.len(),
            args.len()
        )));
    }
    let mut passed = Vec::with_capacity(args.len());
    for (&arg, &param) in args.iter().zip(sig.params.iter()) {
        if scalar(db, param).is_none() {
            let shown = crate::sema::display::show(db, param);
            return Err(refused(format!("`{path}` takes a `{shown}`, which is not a scalar")));
        }
        let size = db.layout(param).size;
        passed.push(bytes_of(arg, size));
    }
    let id = db.instances.intern(Instance::plain(def));
    let mut machine = Machine::new(db);
    machine.step_limit = steps;
    let result = machine.call(id, passed);
    let output = std::mem::take(&mut machine.output);
    match result {
        Ok(bytes) => {
            let value = scalar(db, sig.ret).map(|signed| {
                let bits = word(&bytes);
                let width = 8 * (bytes.len() as u32);
                match signed && (width < 64) {
                    // Shifted up and back down, so the sign fills the rest.
                    true => ((bits << (64 - width)) as i64) >> (64 - width),
                    false => bits as i64,
                }
            });
            Ok(Finished { bytes, value, output })
        }
        Err(error) => {
            let message = match error.file {
                Some(file) => super::render(db, &Diagnostic::comptime(file, error.span, error.kind.clone())),
                None => error.kind.to_string(),
            };
            Err(Stopped { kind: Some(error.kind), message, output })
        }
    }
}

/// The function at `path` from the root of `package`: each name but the
/// last names a module.
fn function(db: &mut Db, package: PackageId, path: &str) -> Option<DefId> {
    let items = db.package_items(package);
    let mut module = items.root;
    let mut names = path.split("::").peekable();
    while let Some(name) = names.next() {
        let symbol = db.interner.intern(name);
        let def = *items.modules.get(&module)?.items.get(&symbol)?;
        match (names.peek(), db.def(def).kind) {
            (None, DefKind::Fn) => return Some(def),
            (Some(_), DefKind::Module) => module = def,
            _ => return None,
        }
    }
    None
}

/// Whether `ty` is a scalar an argument may be, and if so whether it is a
/// signed integer: `None` for any other type. Floats are scalars, but
/// their bits are not read as an integer result.
fn scalar(db: &mut Db, ty: TyId) -> Option<bool> {
    crate::stack::deep(|| match db.types.kind(ty) {
        TyKind::Prim(Prim::I8 | Prim::I16 | Prim::I32 | Prim::I64) => Some(true),
        TyKind::Prim(Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64 | Prim::Bool | Prim::Char) => Some(false),
        TyKind::Prim(Prim::F32 | Prim::F64) => Some(false),
        TyKind::Enum { backing, .. } => scalar(db, backing),
        TyKind::Named { def, .. } if db.def(def).kind == DefKind::Enum => match &db.adt(def).kind {
            crate::sema::items::AdtKind::Enum { backing, .. } => scalar(db, *backing),
            _ => None,
        },
        _ => None,
    })
}
