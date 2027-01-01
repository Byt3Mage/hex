//! The back end that writes C: one file for a whole program, for gcc or clang.
//!
//! It starts from the functions that something outside calls and writes each
//! instance (`mir::instance`) that they lead to, once. What the program does is
//! what the interpreter (`eval`) does: both read the same bodies, layouts, and
//! static data, and where C says less than the MIR, the C that is written says
//! it in full.
//!
//! - `types`: the types of C.
//! - `data`: static data and vtables.
//! - `body`: functions, statements, and places.
//! - `ops`: arithmetic, conversions, and intrinsics.
//! - `vectors`: the same of vectors.
//! - `flags`: what the C compiler is told.
//! - `routines`: which functions it calls on its own.
//! - `hooks`: what the program begins with, its heap, and its trap handler.
//!
//! # What C may not assume
//!
//! The file is compiled with `flags`. Memory has no type in Hexlang, so C must
//! not infer from two types that two pointers differ. Every operation on
//! integers is written so that none overflows, unless that is undefined in the
//! program too.
//!
//! Each instance goes through the last check (`last`) before it is written.
//!
//! # How to add a statement, a value, or an intrinsic
//!
//! Every `match` here is over all variants, so the compiler says where.

mod asm;
mod body;
mod data;
mod flags;
mod hooks;
mod ops;
mod routines;
#[cfg(test)]
pub(crate) mod tests;
mod types;
mod vectors;

pub use flags::{ROUTINE_FLAGS, entry, flags, link_flags, triple};

use std::{
    collections::{BTreeSet, VecDeque},
    fmt::Write,
    rc::Rc,
};

use hex_syntax::{fx::HashMap, list::List, span::Span};

use crate::{
    bodies::tree::FnRef,
    db::Db,
    eval::{DataId, Vtable},
    hooks::Program,
    last,
    mir::instance::{Code, Instance},
    resolve::{DefId, DefKind, PackageId},
    source::FileId,
    target::Features,
    types::ty::{TraitRefId, TyId},
};

/// gcc is not to see a call of `memset` in what `memset` does. clang does not where C has no
/// library, as `-ffreestanding` says.
const ROUTINE_PRELUDE: &str = "\
#ifndef __clang__
#pragma GCC optimize (\"no-tree-loop-distribute-patterns\")
#endif
";

const PRELUDE: &str = include_str!("prelude.h");
/// What comes after it in a program that has vectors
const VECTORS: &str = include_str!("vectors/prelude.h");

/// Why a program without errors cannot be written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    pub kind: FaultKind,
    pub what: String,
    /// The function that it is in, and the line where that is known.
    pub within: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultKind {
    /// The program needs something that this back end cannot write yet.
    Missing,
    /// The program cannot be for this target.
    Wrong,
    /// The last check found what no program without errors has (`last`).
    Mistake,
}

/// Why nothing was written. What it was is in `Writer::faults`.
#[derive(Clone, Copy, Debug)]
struct Failed;

/// The parts of the file, in order.
#[derive(Default)]
struct Out {
    types: String,
    /// The operations on vectors
    vectors: String,
    /// What a function or static data may be used by before it is written.
    declared: String,
    data: String,
    bodies: String,
}

struct Writer<'a> {
    db: &'a mut Db,
    out: Out,
    /// The type of C for each, by the size of the registers that vectors in it are split for
    tys: HashMap<(TyId, u64), Rc<str>>,
    /// Whether it holds a vector that is split
    splits: HashMap<TyId, bool>,
    /// The vector types of C that are declared
    vectors: BTreeSet<String>,
    /// The number of each function of `Out::vectors`, by its name and what `context` it is for
    helpers: HashMap<(String, Features), usize>,
    /// The numbers of vtables in the types of pointers to an `any(...)`.
    objects: BTreeSet<u64>,
    /// The function of C for each, and for which `context` it is
    codes: HashMap<(Code, Features), Rc<str>>,
    /// The functions that are named and not written yet.
    waiting: VecDeque<(Code, Features, Rc<str>)>,
    /// What the function that is being written may use beside what every processor has
    context: Features,
    /// The size of the registers for vectors that it may use, and every function, in bytes
    width: u64,
    base_width: u64,
    data: HashMap<DataId, Rc<str>>,
    statics: HashMap<DefId, Rc<str>>,
    foreign: HashMap<DefId, Rc<str>>,
    /// The functions as values that differ from the functions themselves (`value_of_code`).
    placeless: HashMap<Code, Rc<str>>,
    links: BTreeSet<String>,
    /// Each that something of the program is given for the linker.
    symbols: BTreeSet<String>,
    /// Whether this is `Written::routines`, whose functions are for this program alone.
    is_apart: bool,
    vtables: HashMap<Vtable, Rc<str>>,
    methods: HashMap<TraitRefId, Rc<[data::Method]>>,
    /// The `Place` of each byte of a file where a check may fail.
    places: HashMap<Option<(FileId, u32)>, Rc<str>>,
    /// What an assembly block names, which C does not see.
    kept: BTreeSet<String>,
    /// Whether something was written that uses the heap.
    uses_heap: bool,
    has_thread_locals: bool,
    /// How many temporaries the checks have.
    temps: u32,
    /// The function that is being written
    now: Option<Code>,
    /// What `faults` is about.
    within: String,
    faults: Vec<Fault>,
}

/// A program as C.
#[derive(Clone, Debug)]
pub struct Written {
    pub text: String,
    /// The libraries that supply something it uses, by the names in the source.
    pub links: BTreeSet<String>,
    /// Another file of C, with what a C compiler may call on its own (spec 14.3.2). It is the
    /// same for every program that has none of these functions itself.
    pub routines: String,
}

/// `program` as C. Its packages have no errors.
pub fn write(db: &mut Db, program: &Program) -> Result<Written, Vec<Fault>> {
    let mut writer = Writer::new(db);
    // Each fault is kept, and the rest is still looked at.
    let start = program.start.map(|start| writer.start(start));
    let _ = writer.trap_handler(program.trap_handler);
    for def in writer.exported(program.package) {
        writer.code(Code::Fn(FnRef { def, args: List::EMPTY }));
    }
    writer.all_waiting();
    if writer.uses_heap {
        writer.within = "the program".to_string();
        let _ = writer.heap(program.allocator);
        writer.all_waiting();
    }
    // The checks have asked for the layout of every type that the program needs one of.
    for ty in writer.db.all_waiting() {
        let what = format!("no `comptime` block of `{}` was run", writer.db.show(ty));
        writer.fault(FaultKind::Mistake, what, "the program".to_string());
    }
    if !writer.faults.is_empty() {
        return Err(writer.faults);
    }
    let start = start.and_then(Result::ok).unwrap_or_default();
    let start = format!("{start}{}", writer.system_parts());
    let (symbols, links) = (std::mem::take(&mut writer.symbols), std::mem::take(&mut writer.links));
    let text = writer.whole(&start);
    let routines = routines(db, &symbols)?;
    Ok(Written { text, links, routines })
}

/// The functions of `core` that C calls by their names, but for those in `others`, which the
/// program has.
fn routines(db: &mut Db, others: &BTreeSet<String>) -> Result<String, Vec<Fault>> {
    let mut writer = Writer::new(db);
    writer.is_apart = true;
    let _ = writer.trap_handler(None);
    let called = routines::called(writer.db.target());
    let mut own = writer.exported(Db::CORE);
    own.retain(|&def| {
        let name = writer.symbol(def).unwrap_or_default();
        called.contains(&name.as_str()) && !others.contains(&name)
    });
    // The program does not lead to them, so nothing has looked at what they use.
    writer.db.reach(&own);
    for def in own {
        writer.code(Code::Fn(FnRef { def, args: List::EMPTY }));
    }
    writer.all_waiting();
    if !writer.faults.is_empty() {
        return Err(writer.faults);
    }
    Ok(format!("{ROUTINE_PRELUDE}{}", writer.whole("")))
}

impl<'a> Writer<'a> {
    fn new(db: &'a mut Db) -> Writer<'a> {
        let width = vectors::register_width(db.target().arch, db.target().features);
        Writer {
            db,
            out: Out::default(),
            tys: HashMap::default(),
            splits: HashMap::default(),
            vectors: BTreeSet::new(),
            helpers: HashMap::default(),
            objects: BTreeSet::new(),
            codes: HashMap::default(),
            waiting: VecDeque::new(),
            context: Features::NONE,
            width,
            base_width: width,
            data: HashMap::default(),
            statics: HashMap::default(),
            foreign: HashMap::default(),
            placeless: HashMap::default(),
            links: BTreeSet::new(),
            symbols: BTreeSet::new(),
            is_apart: false,
            vtables: HashMap::default(),
            methods: HashMap::default(),
            places: HashMap::default(),
            kept: BTreeSet::new(),
            uses_heap: false,
            has_thread_locals: false,
            temps: 0,
            now: None,
            within: "the program".to_string(),
            faults: Vec::new(),
        }
    }

    /// The whole file, with `start` at its end.
    fn whole(self, start: &str) -> String {
        let word = self.db.target().word_bytes();
        let Out { types, vectors, declared, data, bodies } = self.out;
        let more = if self.vectors.is_empty() { "" } else { VECTORS };
        let kept: Vec<String> = self.kept.into_iter().collect();
        let kept = match kept.is_empty() {
            true => String::new(),
            false => format!(
                "static const P kept[] __attribute__((used)) = {{{}}};\n",
                kept.join(", ")
            ),
        };
        format!(
            "#define WORD_BYTES {word}\n{PRELUDE}{more}\n// Types\n{types}\n{vectors}// Declarations\n{declared}\n// Data\n{data}\n// Functions\n{bodies}\n{kept}{start}"
        )
    }
}

impl Writer<'_> {
    fn failed(&mut self, what: String) -> Failed {
        self.fault(FaultKind::Missing, what, self.within.clone())
    }

    fn fault(&mut self, kind: FaultKind, what: String, within: String) -> Failed {
        let fault = Fault { kind, what, within };
        if !self.faults.contains(&fault) {
            self.faults.push(fault);
        }
        Failed
    }

    /// The program reaches what it cannot have at `span`, which is shown with the calls that lead
    /// there.
    fn wrong(&mut self, what: String, file: Option<FileId>, span: Option<Span>) -> Failed {
        let mut within = self.within_at(file, span);
        let uses = self.now.map_or(Vec::new(), |now| self.db.uses_on_way(now));
        for ((file, span), around) in uses {
            let Some(around) = around else { break };
            let (file, span) = self.db.shown_at(file, span);
            let source = self.db.sources.get(file);
            let (path, line) = (source.path.display(), source.line(span.start));
            let _ = write!(within, "\n  called at {path}:{line}, in {}", self.db.show_code(around));
        }
        self.fault(FaultKind::Wrong, what, within)
    }

    /// Asks the last check about `instance`, whose spans are in `file`.
    fn last_check(&mut self, instance: &Instance, file: Option<FileId>) -> Result<(), Failed> {
        let mut result = Ok(());
        for last::Found { span, what } in last::check(self.db, instance) {
            let within = self.within_at(file, span);
            result = Err(self.fault(FaultKind::Mistake, what, within));
        }
        result
    }

    /// What is being written, and where `span` in it is.
    fn within_at(&mut self, file: Option<FileId>, span: Option<Span>) -> String {
        let (Some(file), Some(span)) = (file, span) else { return self.within.clone() };
        let (file, span) = self.db.shown_at(file, span);
        let source = self.db.sources.get(file);
        let (path, line) = (source.path.display(), source.line(span.start));
        format!("{} at {path}:{line}", self.within)
    }

    /// Writes every function that is named and not written yet, and those that
    /// they name.
    fn all_waiting(&mut self) {
        while let Some((code, context, name)) = self.waiting.pop_front() {
            self.within = self.db.show_code(code);
            self.now = Some(code);
            let _ = self.function(code, context, &name);
            self.enter(Features::NONE);
        }
    }

    /// The functions of `package` that something outside the program may call.
    fn exported(&mut self, package: PackageId) -> Vec<DefId> {
        let mut found = self.db.package_items(package).defs.clone();
        found.retain(|&def| {
            let is_fn = (self.db.def(def).kind == DefKind::Fn) && self.db.has_default(def);
            is_fn && self.db.member_args(def).is_empty() && self.symbol(def).is_some()
        });
        found
    }

    /// Links the library that supplies `def`, an item of an `extern` block (spec 10.22.13).
    fn link(&mut self, def: DefId) {
        if let Some(block) = self.db.def(def).parent
            && let Some(name) = self.db.attr_text(block, "link")
        {
            self.links.insert(name);
        }
    }

    /// The symbol by which the linker knows the function or the static `def`.
    fn symbol(&mut self, def: DefId) -> Option<String> {
        if let Some(name) = self.db.attr_text(def, "export_name") {
            return Some(name);
        }
        let is_foreign = self
            .db
            .def(def)
            .parent
            .is_some_and(|parent| self.db.def(parent).kind == DefKind::Foreign);
        let is_c = (self.db.def(def).kind == DefKind::Fn) && self.db.signature(def).marks.abi.is_some();
        (is_foreign || is_c).then(|| self.db.name_of(def))
    }

    /// What is written from here on is for processors with `context` too.
    fn enter(&mut self, context: Features) {
        let target = self.db.target();
        self.context = context;
        self.width = vectors::register_width(target.arch, target.features.and(context));
    }

    /// The name of the function of C that is `code`, which is written later.
    fn code(&mut self, code: Code) -> Rc<str> {
        self.code_for(code, Features::NONE)
    }

    /// The same of one that `context` is for, whatever its attributes say.
    fn code_for(&mut self, code: Code, context: Features) -> Rc<str> {
        if let Some(known) = self.codes.get(&(code, context)) {
            return known.clone();
        }
        let shown: String = self.db.show_code(code);
        let mut name = format!("f{}", self.codes.len());
        // The name is for whoever reads a profile or a stack of calls.
        let shown = shown.strip_prefix('`').unwrap_or(&shown);
        for part in shown.split(|letter: char| !letter.is_ascii_alphanumeric()) {
            if !part.is_empty() && (name.len() < 80) {
                let _ = write!(name, "_{part}");
            }
        }
        let name: Rc<str> = name.into();
        self.codes.insert((code, context), name.clone());
        self.waiting.push_back((code, context, name.clone()));
        name
    }
}

/// `text` as a literal of C.
fn quoted(text: &[u8]) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for &byte in text {
        match byte {
            b'"' | b'\\' => {
                out.push('\\');
                out.push(byte.into());
            }
            // `??` may start a trigraph.
            b' '..=b'~' if byte != b'?' => out.push(byte.into()),
            _ => {
                let _ = write!(out, "\\{byte:03o}");
            }
        }
    }
    out.push('"');
    out
}
