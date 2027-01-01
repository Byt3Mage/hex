//! Functions: their signatures, their statements, and the places in them.
//!
//! Each block of the MIR is a label, and each statement is one or a few of C.
//! What takes no memory is not there: not as a parameter, a result, or a local.

use std::{fmt::Write, rc::Rc};

use hex_syntax::{index::Idx, span::Span};

use super::{
    Failed, Writer,
    flags::for_features,
    ops::Known,
    quoted,
    types::{Told, Way, int, told},
};
use crate::{
    bodies::tree::FnRef,
    eval::info::{Bits, Form, Info},
    mir::{
        BlockId, Const, ConstKind, Convert, Exit, Operand, Part, PlaceId, Step, Stmt, Trap, Value,
        instance::{self, Code, Glue, Instance, Target},
        lanes::Lanes,
    },
    resolve::DefId,
    source::FileId,
    target::Features,
    types::ty::{Arg, TyId, TyKind},
};

const ALWAYS: &str = "inline __attribute__((always_inline)) ";

/// Where a value is, in C.
#[derive(Clone, Debug)]
pub enum At {
    /// What can be read and assigned.
    Value(String),
    /// Some bits of the integer in `whole`.
    Bits {
        whole: String,
        ty: &'static str,
        bits: Bits,
    },
    /// What has no fixed size: where it starts, how many elements it has, and
    /// the pointer to it when there is one that is written already.
    Unsized {
        start: String,
        len: String,
        whole: Option<String>,
    },
}

/// The function that is being written.
pub struct Here {
    pub instance: Rc<Instance>,
    /// By the slot of the type.
    pub infos: Vec<Rc<Info>>,
    pub file: Option<FileId>,
    /// Whether it is given the place of its call (`Writer::takes_place`).
    takes_place: bool,
    way: Way,
}

impl Here {
    pub fn info(&self, place: PlaceId) -> &Rc<Info> {
        &self.infos[self.instance.body()[place].ty.index()]
    }

    fn local(&self, local: usize) -> &Rc<Info> {
        &self.infos[self.instance.body().locals[local].ty.index()]
    }
}

impl Writer<'_> {
    // ---------------------------------------------------------------------
    // Functions

    /// Writes the function of C for `code`. One for a `context` is only called from functions
    /// that are for it too.
    pub fn function(&mut self, code: Code, context: Features, name: &str) -> Result<(), Failed> {
        let Some(instance) = self.db.instance(code) else {
            return Err(self.failed("a function with an error".to_string()));
        };
        let of = match code {
            Code::Fn(FnRef { def, .. }) | Code::Computed { of: FnRef { def, .. }, .. } => Some(def),
            Code::Closure { id, .. } => Some(self.db.closures[id.0 as usize].def),
            Code::Glue(_) => None,
        };
        let file = of.map(|def| self.db.def(def).file);
        self.last_check(&instance, file)?;
        let mut infos = Vec::with_capacity(instance.tables.tys.len());
        for &ty in &instance.tables.tys {
            infos.push(self.info(ty)?);
        }
        let is_shared = context.is_empty();
        let context = match of {
            Some(def) if is_shared => self.features(def)?,
            _ => context,
        };
        self.enter(context);
        let takes_place = self.takes_place(code);
        let way = self.way(code, is_shared);
        let here = Here { instance, infos, file, takes_place, way };
        let body = here.instance.body();
        let mut head = match here.local(0).size {
            0 => "void".to_string(),
            _ => self.passed_ty(here.local(0).ty, way)?.to_string(),
        };
        let mut params = Vec::with_capacity(body.params + 1);
        // Those that come in as another type of C than they have here
        let mut converted = String::new();
        for param in 1..=body.params {
            if here.local(param).size > 0 {
                let given = self.passed_ty(here.local(param).ty, way)?;
                let own = self.ty(here.local(param).ty)?;
                if own == given {
                    params.push(format!("{given} l{param}"));
                } else {
                    params.push(format!("{given} given{param}"));
                    let _ = writeln!(converted, "    {own} l{param} = BITS({own}, given{param});");
                }
            }
        }
        if takes_place {
            params.push("const Place *at".to_string());
        }
        let params = if params.is_empty() { "void".to_string() } else { params.join(", ") };
        let _ = write!(head, " {name}({params})");
        let (place, symbol) = match code {
            Code::Fn(FnRef { def, .. }) => self.linkage(def)?,
            // A comparison or a sum of two numbers is no more than a call of it.
            Code::Glue(Glue::Method(of)) if self.is_of_number(of) => (format!("static {ALWAYS}"), String::new()),
            _ => ("static ".to_string(), String::new()),
        };
        let place = match context.is_empty() {
            true => place,
            false => place + &for_features(self.db.target().arch, context),
        };
        let _ = writeln!(self.out.declared, "{place}{head}{symbol};");

        let mut out = String::new();
        let _ = writeln!(
            out,
            "\n{}{head} {{",
            if place.contains("static") { "static " } else { "" }
        );
        if of.is_some_and(|def| self.db.has_attr(def, "naked")) && matches!(code, Code::Fn(_)) {
            let at = body.spans.last().copied().unwrap_or_default();
            out.push_str(&self.naked(&here, &body.asms[0], at)?);
            out.push_str("}\n");
            self.out.bodies.push_str(&out);
            return Ok(());
        }
        out.push_str(&converted);
        for local in (0..body.locals.len()).filter(|&local| (local == 0) || (local > body.params)) {
            if here.local(local).size > 0 {
                let ty = self.ty(here.local(local).ty)?;
                let _ = writeln!(out, "    {ty} l{local};");
            }
        }
        for (index, block) in body.blocks.iter().enumerate() {
            if index > 0 {
                let _ = writeln!(out, "b{index}:;");
            }
            for index in block.stmts.range() {
                self.stmt(&here, &mut out, body.stmts[index], body.spans[index])?;
            }
            self.exit(&here, &mut out, block.exit, index)?;
        }
        out.push_str("}\n");
        self.out.bodies.push_str(&out);
        Ok(())
    }

    /// Whether the function of C for `code` has one more parameter: where it is called, or 0
    /// when that is not known. What it traps for is then shown there (spec 4.6.29).
    fn takes_place(&mut self, code: Code) -> bool {
        matches!(code, Code::Fn(of) if self.db.has_attr(of.def, "at_caller"))
    }

    /// The function of C for `code` as a value, which has only the parameters that its type
    /// says.
    pub fn value_of_code(&mut self, code: Code) -> Result<Rc<str>, Failed> {
        let name = self.code(code);
        if !self.takes_place(code) {
            return Ok(name);
        }
        if let Some(known) = self.placeless.get(&code) {
            return Ok(known.clone());
        }
        let Some(instance) = self.db.instance(code) else {
            return Err(self.failed("a function with an error".to_string()));
        };
        let locals = &instance.body().locals;
        let mut tys = Vec::with_capacity(instance.body().params + 1);
        for local in &locals[..=instance.body().params] {
            tys.push(self.info(instance.tables[local.ty])?);
        }
        let way = self.way(code, true);
        let ret = self.result(tys[0].ty, way)?;
        let (mut params, mut given) = (Vec::new(), Vec::new());
        for (index, info) in tys.iter().enumerate().skip(1).filter(|(_, info)| info.size > 0) {
            params.push(format!("{} l{index}", self.passed_ty(info.ty, way)?));
            given.push(format!("l{index}"));
        }
        given.push("0".to_string());
        let params = if params.is_empty() { "void".to_string() } else { params.join(", ") };
        let head = format!("static {ret} {name}_value({params})");
        let back = if tys[0].size > 0 { "return " } else { "" };
        let _ = writeln!(self.out.declared, "{head};");
        let _ = writeln!(self.out.bodies, "\n{head} {{ {back}{name}({}); }}", given.join(", "));
        let value: Rc<str> = format!("{name}_value").into();
        self.placeless.insert(code, value.clone());
        Ok(value)
    }

    /// What is before and after the declaration of the function `def`.
    fn linkage(&mut self, def: DefId) -> Result<(String, String), Failed> {
        let mut place = match self.symbol(def) {
            Some(_) => String::new(),
            None => "static ".to_string(),
        };
        let way = self
            .db
            .attr_name(def, "inline")
            .map(|name| self.db.text(name).to_string());
        match (self.db.has_attr(def, "inline"), way.as_deref()) {
            (_, Some("always")) => place.push_str(ALWAYS),
            (_, Some("never")) => place.push_str("__attribute__((noinline)) "),
            (true, _) => place.push_str("inline "),
            _ => {}
        }
        if self.db.has_attr(def, "naked") {
            // Its body does not tell C what it does, so C is to conclude nothing from it.
            place.push_str("__attribute__((naked, noinline, noipa)) ");
        }
        if self.db.has_attr(def, "cold") {
            place.push_str("__attribute__((cold)) ");
        }
        if self.is_apart {
            // A library that the program is linked with keeps its own.
            place.push_str("__attribute__((visibility(\"hidden\"))) ");
        }
        place.push_str(&self.section(def));
        let symbol = self.symbol(def).map_or(String::new(), |name| {
            let written = format!(" SYMBOL({})", quoted(name.as_bytes()));
            self.symbols.insert(name);
            written
        });
        Ok((place, symbol))
    }

    /// What code in the function `def`, that of its closures included, may use beside what every
    /// processor has that the program is for.
    fn features(&mut self, def: DefId) -> Result<Features, Failed> {
        let features = self.db.target_features(def);
        let arch = self.db.target().arch;
        let foreign = features.not_of(arch);
        if !foreign.is_empty() {
            let names: Vec<&str> = foreign.names().collect();
            let what = format!(
                "a function for processors with `{}` is reached in a program for `{}`, which has no such; \
                 choose one with `comptime if` on `core::target::ARCH`",
                names.join("` and `"),
                arch.name()
            );
            return Err(self.wrong(what, None, None));
        }
        Ok(features.without(self.db.target().features))
    }

    /// What the function for `code` is for when it is called from here: what this one is, when it
    /// is always a part of its caller, as those of `core` for vectors are, and does not say
    /// itself.
    fn context_of(&mut self, code: Code) -> Result<Features, Failed> {
        let def = match code {
            _ if self.context.is_empty() => return Ok(Features::NONE),
            Code::Fn(FnRef { def, .. }) if self.symbol(def).is_none() => def,
            // A closure goes where its function does.
            Code::Closure { id, .. } => self.db.closures[id.0 as usize].def,
            // The call of a value has no more in it than the call of what the value is.
            Code::Glue(Glue::Call { .. }) => return Ok(self.context),
            _ => return Ok(Features::NONE),
        };
        let is_part = self
            .db
            .attr_name(def, "inline")
            .is_some_and(|name| self.db.text(name) == "always");
        Ok(match is_part && self.features(def)?.without(self.context).is_empty() {
            true => self.context,
            false => Features::NONE,
        })
    }

    /// How the function for `code` takes values. `is_shared` says that it is for every processor.
    fn way(&mut self, code: Code, is_shared: bool) -> Way {
        let is_c = match code {
            Code::Fn(of) | Code::Glue(Glue::Method(of)) => self.is_c(of.def),
            Code::Glue(Glue::Function(ty)) if let TyKind::Closure { id, .. } = self.db.types.kind(ty) => {
                self.db.closures[id.0 as usize].is_c
            }
            _ => false,
        };
        match is_shared {
            _ if is_c => Way::C,
            true => Way::Shared,
            false => Way::Apart,
        }
    }

    fn is_c(&mut self, def: DefId) -> bool {
        self.db.signature(def).marks.abi.is_some()
    }

    /// `value`, of the type `ty`, as a function takes it or gives it.
    fn passed(&mut self, value: String, ty: TyId, way: Way) -> Result<String, Failed> {
        let (own, to) = (self.ty(ty)?, self.passed_ty(ty, way)?);
        Ok(if own == to { value } else { format!("BITS({to}, {value})") })
    }

    /// What puts the function or static `def` in the section that its attribute names.
    pub(super) fn section(&mut self, def: DefId) -> String {
        match self.db.attr_text(def, "link_section") {
            Some(name) => format!("__attribute__((section({}))) ", quoted(name.as_bytes())),
            None => String::new(),
        }
    }

    /// Whether `of` is what an integer type has for a method of a trait.
    fn is_of_number(&self, of: FnRef) -> bool {
        match self.db.types.list(of.args).first() {
            Some(&Arg::Ty(ty)) => matches!(self.db.types.kind(ty), TyKind::Int { .. } | TyKind::Size { .. }),
            _ => false,
        }
    }

    /// The function `def` of an `extern` block.
    pub fn foreign(&mut self, def: DefId) -> Result<Rc<str>, Failed> {
        if let Some(known) = self.foreign.get(&def) {
            return Ok(known.clone());
        }
        let symbol = self.db.name_of(def);
        let name: Rc<str> = format!("x{}_{symbol}", self.foreign.len()).into();
        let signature = self.db.signature(def);
        let mut params = Vec::new();
        for &param in &signature.params {
            let param = instance::known(self.db, param);
            params.push(self.shared_ty(param)?.to_string());
        }
        if signature.variadic {
            params.push("...".to_string());
        } else if params.is_empty() {
            params.push("void".to_string());
        }
        let ret = instance::known(self.db, signature.ret);
        let ret = self.result(ret, Way::C)?;
        let _ = writeln!(
            self.out.declared,
            "extern {ret} {name}({}) SYMBOL(\"{symbol}\");",
            params.join(", ")
        );
        self.foreign.insert(def, name.clone());
        self.link(def);
        Ok(name)
    }

    /// The type of C for the result of a function.
    fn result(&mut self, ty: TyId, way: Way) -> Result<String, Failed> {
        match self.info(ty)?.size {
            0 => Ok("void".to_string()),
            _ => Ok(self.passed_ty(ty, way)?.to_string()),
        }
    }

    /// Where a check at `span` that fails is shown: where the function was called, when it is
    /// given that, and otherwise at `span`.
    pub fn shown_place(&mut self, here: &Here, span: Span) -> String {
        let own = self.place_of(here, span);
        match here.takes_place {
            true => format!("(at ? at : {own})"),
            false => own.to_string(),
        }
    }

    /// Where `span` is: the address of a `Place`.
    fn place_of(&mut self, here: &Here, span: Span) -> Rc<str> {
        let key = here.file.map(|file| (file, span.start));
        if let Some(known) = self.places.get(&key) {
            return known.clone();
        }
        let (file, line, column) = match here.file {
            Some(file) => self.db.line_and_column(file, span),
            // A body that the compiler wrote is nowhere in the source.
            None => ("generated".to_string(), 0, 0),
        };
        let name = format!("p{}", self.places.len());
        let _ = writeln!(
            self.out.declared,
            "static const Place {name} = {{{{{}, {}}}, {line}, {column}}};",
            self.text(&file),
            file.len()
        );
        let name: Rc<str> = format!("&{name}").into();
        self.places.insert(key, name.clone());
        name
    }

    // ---------------------------------------------------------------------
    // Statements

    fn stmt(&mut self, here: &Here, out: &mut String, stmt: Stmt, span: Span) -> Result<(), Failed> {
        match stmt {
            Stmt::Set { to, value } => self.set(here, out, to, value, span),
            Stmt::Call { to, callee, args } => {
                let args = &here.instance.body()[args];
                let target = here.instance.target(callee);
                self.call(here, out, target, args, to, span)
            }
            Stmt::Drop(parts) => {
                for &part in &here.instance.body()[parts] {
                    self.drop_part(here, out, part)?;
                }
                Ok(())
            }
            Stmt::Bounds(place) => self.bounds(here, out, place, span),
            // C sees where a local is used last, and the checkers are done.
            Stmt::End(_) | Stmt::Use(_) => Ok(()),
            Stmt::Asm(asm) => self.asm(here, out, &here.instance.body()[asm], span),
        }
    }

    fn exit(&mut self, here: &Here, out: &mut String, exit: Exit, index: usize) -> Result<(), Failed> {
        let goto = |to: BlockId| match to.index() == (index + 1) {
            true => String::new(),
            false => format!("goto b{};", to.index()),
        };
        match exit {
            Exit::Goto(to) => {
                if to.index() != (index + 1) {
                    let _ = writeln!(out, "    goto b{};", to.index());
                }
            }
            Exit::Switch { on, cases, otherwise } => {
                let (value, info) = self.operand(here, on)?;
                let cases = &here.instance.body()[cases];
                let ty = self.ty(info.ty)?;
                if let &[(case, to)] = cases {
                    let _ = writeln!(
                        out,
                        "    if ({value} == ({ty}){}) goto b{}; {}",
                        number(case),
                        to.index(),
                        goto(otherwise)
                    );
                    return Ok(());
                }
                let _ = writeln!(out, "    switch ({value}) {{");
                for &(case, to) in cases {
                    let _ = writeln!(out, "        case ({ty}){}: goto b{};", number(case), to.index());
                }
                let _ = writeln!(out, "        default: goto b{};\n    }}", otherwise.index());
            }
            Exit::Return => {
                let result = match here.local(0).size {
                    0 => String::new(),
                    _ => format!(" {}", self.passed("l0".to_string(), here.local(0).ty, here.way)?),
                };
                let _ = writeln!(out, "    return{result};");
            }
            Exit::Unreachable => out.push_str("    __builtin_unreachable();\n"),
        }
        Ok(())
    }

    /// Checks the last step of `place`.
    fn bounds(&mut self, here: &Here, out: &mut String, place: PlaceId, span: Span) -> Result<(), Failed> {
        let own = here.instance.body()[place];
        let Some(parent) = own.parent else { return Ok(()) };
        let len = self.len(here, parent)?;
        let at = self.shown_place(here, span);
        let test = match own.step {
            Step::Index(index) => format!("l{} >= {len}", index.index()),
            Step::FromStart(index) => format!("{index}ull >= {len}"),
            Step::Range { start, end } => {
                let (start, end) = (start.index(), end.index());
                format!("(l{start} > l{end}) || (l{end} > {len})")
            }
            _ => return Ok(()),
        };
        let _ = writeln!(out, "    if (UNLIKELY({test})) trap({}, {at});", Trap::Bounds.code());
        if let (Step::Range { start, end }, Form::Str) = (own.step, &here.info(parent).form) {
            let At::Unsized { start: text, .. } = self.at(here, parent)? else { return Ok(()) };
            for index in [start.index(), end.index()] {
                // Every byte of a character but its first starts with these bits.
                let _ = writeln!(
                    out,
                    "    if (UNLIKELY((l{index} < {len}) && ((((u8 *){text})[l{index}] & 0xc0) == 0x80))) trap({}, {at});",
                    Trap::CharBoundary.code()
                );
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Drops

    fn drop_part(&mut self, here: &Here, out: &mut String, part: Part) -> Result<(), Failed> {
        match part {
            Part::Value(place) => {
                let info = here.info(place).clone();
                if !self.db.drops(info.ty) {
                    return Ok(());
                }
                match (self.at(here, place)?, &info.form) {
                    (At::Unsized { start, whole: Some(whole), .. }, Form::Any) => {
                        let _ = writeln!(
                            out,
                            "    if (WORD({whole}.v[0], DROP)) ((void (*)(P))WORD({whole}.v[0], DROP))({start});"
                        );
                    }
                    (At::Unsized { start, len, .. }, _) => {
                        let glue = self.code(Code::Glue(Glue::Drop(info.ty)));
                        let _ = writeln!(out, "    {glue}((S){{{start}, {len}}});");
                    }
                    (At::Value(value), _) => {
                        let glue = self.code(Code::Glue(Glue::Drop(info.ty)));
                        let _ = writeln!(out, "    {glue}((P)&{value});");
                    }
                    (At::Bits { .. }, _) => return Err(self.failed("a drop in a packed struct".to_string())),
                }
            }
            Part::Block(place) => {
                let info = here.info(place).clone();
                self.uses_heap = true;
                let At::Value(own) = self.at(here, place)? else {
                    return Err(self.failed("a `*own` in a packed struct".to_string()));
                };
                match info.form {
                    Form::Thin(to) => {
                        let to = self.info(to)?;
                        if to.size > 0 {
                            let _ = writeln!(out, "    heap_free({own}, {}ull, {}ull);", to.size, to.align);
                        }
                    }
                    Form::Wide(to) => {
                        let (size, align) = match &self.info(to)?.form {
                            Form::Slice(elem) => (elem.size, elem.align),
                            _ => (1, 1),
                        };
                        if size > 0 {
                            let _ = writeln!(
                                out,
                                "    if ({own}.n) heap_free({own}.p, {own}.n * {size}ull, {align}ull);"
                            );
                        }
                    }
                    Form::Object { .. } => {
                        let _ = writeln!(
                            out,
                            "    if (WORD({own}.v[0], SIZE)) heap_free({own}.p, WORD({own}.v[0], SIZE), WORD({own}.v[0], ALIGN));"
                        );
                    }
                    _ => return Err(self.failed("the block of what is no `*own`".to_string())),
                }
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Places

    pub fn at(&mut self, here: &Here, place: PlaceId) -> Result<At, Failed> {
        let own = here.instance.body()[place];
        let info = here.info(place).clone();
        let Some(parent) = own.parent else {
            return Ok(At::Value(match own.step {
                // What takes no memory still has a place, for its address.
                Step::Local(_) if info.size == 0 => format!("(*(Z *)(W){}ull)", info.align),
                Step::Local(local) => format!("l{}", local.index()),
                Step::Static(def) => {
                    let name = self.static_data(def)?;
                    match info.size {
                        0 => format!("(*(Z *)&{name})"),
                        _ => format!("(*({} *)&{name})", self.ty(info.ty)?),
                    }
                }
                _ => return Err(self.failed("a place without the one it is in".to_string())),
            }));
        };
        let above = here.info(parent).clone();
        let base = self.at(here, parent)?;
        let whole = |base: At| match base {
            At::Value(value) => value,
            At::Bits { whole, .. } => whole,
            At::Unsized { start, .. } => start,
        };
        match own.step {
            Step::Field(index) | Step::Payload(index) => {
                if let Form::Packed(fields) = &above.form {
                    let bits = fields[index as usize];
                    return Ok(match base {
                        At::Bits { whole, ty, bits: outer } => At::Bits {
                            whole,
                            ty,
                            bits: Bits { from: outer.from + bits.from, ..bits },
                        },
                        base => At::Bits {
                            whole: whole(base),
                            ty: int(false, above.size),
                            bits,
                        },
                    });
                }
                let base = whole(base);
                if info.size == 0 {
                    return Ok(At::Value(format!("AT(Z, &{base}, {})", above.offset(index))));
                }
                Ok(At::Value(match own.step {
                    Step::Field(_) => format!("{base}.f{index}"),
                    _ => match told(&above) {
                        Some(Told::Unused { .. }) => base,
                        _ => format!("{base}.v{index}.v"),
                    },
                }))
            }
            Step::Deref => {
                let pointer = self.read(here, parent)?;
                Ok(match &above.form {
                    Form::Thin(_) => match info.size {
                        0 => At::Value(format!("(*(Z *){pointer})")),
                        _ => At::Value(format!("(*({} *){pointer})", self.ty(info.ty)?)),
                    },
                    Form::Wide(_) => At::Unsized {
                        start: format!("{pointer}.p"),
                        len: format!("{pointer}.n"),
                        whole: Some(pointer),
                    },
                    Form::Object { .. } => At::Unsized {
                        start: format!("{pointer}.p"),
                        len: "0".to_string(),
                        whole: Some(pointer),
                    },
                    _ => return Err(self.failed("what a function points at".to_string())),
                })
            }
            Step::Index(index) => {
                let index = format!("l{}", index.index());
                self.element(&above, base, &index, &info)
            }
            Step::FromStart(index) => self.element(&above, base, &index.to_string(), &info),
            Step::FromEnd { back, .. } => {
                let len = self.len(here, parent)?;
                self.element(&above, base, &format!("({len} - {back})"), &info)
            }
            Step::Range { start, end } => {
                let (start, end) = (format!("l{}", start.index()), format!("l{}", end.index()));
                let len = format!("({end} - {start})");
                self.part(&above, base, &start, len)
            }
            Step::Middle { front, back } => {
                let len = self.len(here, parent)?;
                match (&above.form, info.size) {
                    (Form::Array { .. }, 0) => Ok(At::Value(format!("AT(Z, &{}, 0)", whole(base)))),
                    (Form::Array { .. }, _) => {
                        let ty = self.ty(info.ty)?;
                        Ok(At::Value(format!("(*({ty} *)&{}.e[{front}])", whole(base))))
                    }
                    _ => self.part(&above, base, &front.to_string(), format!("({len} - {})", front + back)),
                }
            }
            Step::Local(_) | Step::Static(_) => Err(self.failed("a local in another place".to_string())),
        }
    }

    /// The element `index` of the array or the slice in `base`.
    fn element(&mut self, above: &Info, base: At, index: &str, info: &Info) -> Result<At, Failed> {
        Ok(At::Value(match (base, info.size) {
            (At::Value(value), 0) => format!("AT(Z, &{value}, 0)"),
            (At::Value(value), _) => match above.form {
                Form::Array { .. } => format!("{value}.e[{index}]"),
                Form::Vector { .. } => self.lane(above, &value, index)?,
                _ => return Err(self.failed("an element of what has none".to_string())),
            },
            (At::Unsized { start, .. }, 0) => format!("(*(Z *){start})"),
            (At::Unsized { start, .. }, _) => format!("(({} *){start})[{index}]", self.ty(info.ty)?),
            (At::Bits { .. }, _) => return Err(self.failed("an element in a packed struct".to_string())),
        }))
    }

    /// So many elements from `front` on of the array, the slice, or the `str` in
    /// `base`.
    fn part(&mut self, above: &Info, base: At, front: &str, len: String) -> Result<At, Failed> {
        let elem = match &above.form {
            Form::Array { elem, .. } | Form::Slice(elem) => elem.size,
            _ => 1,
        };
        let start = match base {
            At::Value(value) => format!("&{value}"),
            At::Unsized { start, .. } => start,
            At::Bits { .. } => return Err(self.failed("a range in a packed struct".to_string())),
        };
        Ok(At::Unsized {
            start: format!("((P)((u8 *){start} + ({front} * {elem}ull)))"),
            len,
            whole: None,
        })
    }

    /// How many elements the array, the slice, or the `str` in `place` has.
    pub fn len(&mut self, here: &Here, place: PlaceId) -> Result<String, Failed> {
        if let Form::Array { len, .. } | Form::Vector { len, .. } = here.info(place).form {
            return Ok(format!("{len}ull"));
        }
        match self.at(here, place)? {
            At::Unsized { len, .. } => Ok(len),
            _ => Err(self.failed("the length of what has none".to_string())),
        }
    }

    /// The value in `place`, which takes memory.
    pub fn read(&mut self, here: &Here, place: PlaceId) -> Result<String, Failed> {
        match self.at(here, place)? {
            At::Value(value) => Ok(value),
            At::Bits { whole, bits, .. } => {
                let info = here.info(place).clone();
                let ty = self.ty(info.ty)?;
                let signed = match info.form {
                    Form::Int { signed, .. } => signed,
                    Form::Union(ref tags) => tags.signed,
                    _ => false,
                };
                let up = 64 - bits.width.clamp(1, 64);
                let down = up;
                let wide = if signed { "i64" } else { "u64" };
                let left = up.saturating_sub(bits.from);
                // The bits go to the top, and down again with the sign.
                Ok(match up >= bits.from {
                    true => format!("({ty})(({wide})((u64){whole} << {left}) >> {down})"),
                    false => format!("({ty})(({wide})(((u64){whole} >> {}) << {up}) >> {down})", bits.from),
                })
            }
            At::Unsized { .. } => Err(self.failed("a value of no fixed size".to_string())),
        }
    }

    /// The address of `place`, as the pointer of the type `to`.
    pub fn address(&mut self, here: &Here, place: PlaceId) -> Result<String, Failed> {
        Ok(match self.at(here, place)? {
            At::Value(value) => format!("(P)&{value}"),
            At::Unsized { whole: Some(whole), .. } => whole,
            At::Unsized { start, len, .. } => format!("(S){{{start}, {len}}}"),
            At::Bits { .. } => return Err(self.failed("the address of a field of a packed struct".to_string())),
        })
    }

    /// Writes `value` to `to`.
    pub fn store(&mut self, here: &Here, out: &mut String, to: PlaceId, value: &str) -> Result<(), Failed> {
        match self.at(here, to)? {
            At::Value(place) => _ = writeln!(out, "    {place} = {value};"),
            At::Bits { whole, ty, bits } => {
                let mask = (u64::MAX >> (64 - bits.width.clamp(1, 64))) << bits.from;
                let _ = writeln!(
                    out,
                    "    {whole} = ({ty})(((u64){whole} & ~{mask}ull) | (((u64)({value}) << {}) & {mask}ull));",
                    bits.from
                );
            }
            At::Unsized { .. } => return Err(self.failed("an assignment of no fixed size".to_string())),
        }
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Operands

    /// The value of the operand. For one that takes no memory, it is nothing.
    pub fn operand(&mut self, here: &Here, operand: Operand) -> Result<(String, Rc<Info>), Failed> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                let info = here.info(place).clone();
                match info.size {
                    0 => Ok((String::new(), info)),
                    _ => Ok((self.read(here, place)?, info)),
                }
            }
            Operand::Const(slot) => {
                let own = here.instance.tables[slot];
                let info = self.info(own.ty)?;
                match info.size {
                    0 => Ok((String::new(), info)),
                    _ => Ok((self.constant(here, own, &info)?, info)),
                }
            }
        }
    }

    fn constant(&mut self, here: &Here, own: Const, info: &Info) -> Result<String, Failed> {
        Ok(match own.kind {
            ConstKind::Void => String::new(),
            ConstKind::Int(value) => format!("({}){}", self.ty(info.ty)?, number(value)),
            ConstKind::Float(bits) => float(f64::from_bits(bits), info.size),
            ConstKind::Str(text) => {
                let text = self.db.text(text).to_string();
                format!("(S){{{}, {}}}", self.text(&text), text.len())
            }
            ConstKind::CStr(text) => {
                let text = self.db.text(text).to_string();
                self.text(&text)
            }
            ConstKind::TypeId(ty) => format!("{}ull", self.db.type_id(ty)),
            ConstKind::Item { of, by_ref } => {
                let Target::Code(code) = instance::resolve(self.db, of) else {
                    return Err(self.failed(format!("the constant `{}`", self.db.path(of.def))));
                };
                self.computed(code, by_ref, info)?
            }
            ConstKind::Computed { index, by_ref } => {
                let Some(of) = self.db.function_of(here.instance.code) else {
                    return Err(self.failed("a computed value".to_string()));
                };
                self.computed(Code::Computed { of, index }, by_ref, info)?
            }
            ConstKind::Fn(of) => match instance::resolve(self.db, of) {
                Target::Code(code) => format!("(P){}", self.value_of_code(code)?),
                Target::Foreign(def) => format!("(P){}", self.foreign(def)?),
                _ => return Err(self.failed(format!("`{}` as a value", self.db.path(of.def)))),
            },
            ConstKind::Closure(ty) => format!("(P){}", self.code(Code::Glue(Glue::Function(ty)))),
            ConstKind::Value(value) => return Err(self.failed(format!("the value `{}`", self.db.show_value(value)))),
            ConstKind::TypeInfo { .. } | ConstKind::Offset { .. } | ConstKind::Satisfies { .. } => {
                unreachable!("an instance has the answer")
            }
            // Only a closure that a constant holds may have one, to compare it.
            ConstKind::Type(ty) => format!("{}ull", ty.to_bits()),
        })
    }

    /// The value that `code` gave at compile time, or its address.
    fn computed(&mut self, code: Code, by_ref: bool, info: &Info) -> Result<String, Failed> {
        let Some(id) = self.db.value_of(code) else {
            return Err(self.failed("a constant with an error".to_string()));
        };
        if !by_ref
            && info.is_number()
            && let Some(bits) = self.db.data(id).number(0, info.size as usize)
        {
            let ty = self.ty(info.ty)?;
            return Ok(match info.form {
                Form::Float if info.size == 4 => float(f32::from_bits(bits as u32).into(), 4),
                Form::Float => float(f64::from_bits(bits), 8),
                _ => format!("({ty}){bits}ull"),
            });
        }
        let name = self.data(id)?;
        Ok(match by_ref {
            true => format!("(P)&{name}"),
            false => format!("(*(const {} *)&{name})", self.ty(info.ty)?),
        })
    }

    // ---------------------------------------------------------------------
    // What a `Set` writes

    fn set(&mut self, here: &Here, out: &mut String, to: PlaceId, value: Value, span: Span) -> Result<(), Failed> {
        let info = here.info(to).clone();
        if info.size == 0 {
            return Ok(());
        }
        let of_vectors = match value {
            Value::Unary(op, a) => Some((Lanes::Unary(op), a, None)),
            Value::Binary(op, a, b) => Some((Lanes::Binary(op), a, Some(b))),
            Value::Convert(Convert::Number, a) => Some((Lanes::Convert, a, None)),
            _ => None,
        };
        if let Some((what, a, b)) = of_vectors {
            let mut given = vec![self.known(here, a)?];
            if let Form::Vector { .. } = given[0].info.form {
                if let Some(b) = b {
                    given.push(self.known(here, b)?);
                }
                return self.lanes(here, out, what, None, &given, to, span);
            }
        }
        let body = here.instance.body();
        let made = match value {
            Value::Use(operand) => self.operand(here, operand)?.0,
            Value::Borrow { place, .. } | Value::Address { place, .. } => self.address(here, place)?,
            Value::Unary(op, operand) => {
                let operand = self.known(here, operand)?;
                self.unary(here, out, op, &operand, &info, span)?
            }
            Value::Binary(crate::mir::BinOp::Concat, a, b) => {
                let (a, b) = (self.operand(here, a)?, self.operand(here, b)?);
                let ty = self.ty(info.ty)?;
                let mut made = format!("({{ {ty} made; ");
                let mut at = 0;
                for (value, own) in [a, b].iter().filter(|(_, own)| own.size > 0) {
                    let ty = self.ty(own.ty)?;
                    let _ = write!(made, "AT({ty}, &made, {at}) = {value}; ");
                    at += own.size;
                }
                made.push_str("made; })");
                made
            }
            Value::Binary(op, a, b) => {
                let (a, b) = (self.known(here, a)?, self.known(here, b)?);
                self.binary(here, out, op, &a, &b, &info, span)?
            }
            Value::Convert(how, operand) => {
                let operand = self.known(here, operand)?;
                self.convert(how, &operand, &info)?
            }
            Value::Build(parts) => self.build(here, &body[parts], &info)?,
            Value::Variant { index, payload } => {
                let (payload, own) = self.operand(here, payload)?;
                match self.variant(&info, index, &payload, &own)? {
                    Some(made) => made,
                    None => return self.store_none(here, out, to, &info),
                }
            }
            Value::Repeat { value, .. } => {
                let (value, own) = self.operand(here, value)?;
                let Form::Array { len, .. } = info.form else {
                    return Err(self.failed("copies in what is no array".to_string()));
                };
                let (ty, elem) = (self.ty(info.ty)?, self.ty(own.ty)?);
                let _ = writeln!(
                    out,
                    "    {{ {ty} made; {elem} each = {value}; for (W i = 0; i < {len}ull; i++) made.e[i] = each;"
                );
                self.store(here, out, to, "made")?;
                out.push_str("    }\n");
                return Ok(());
            }
            Value::Tag(place) => self.tag(here, place, &info)?,
            Value::Len(place) => self.len(here, place)?,
            Value::TypeOf(place) => {
                let At::Unsized { whole: Some(whole), .. } = self.at(here, place)? else {
                    return Err(self.failed("the type of what is no `any(...)`".to_string()));
                };
                format!("ID({whole}.v[0])")
            }
        };
        self.store(here, out, to, &made)
    }

    fn known(&mut self, here: &Here, operand: Operand) -> Result<Known, Failed> {
        let (value, info) = self.operand(here, operand)?;
        Ok(Known { value, info })
    }

    fn build(&mut self, here: &Here, parts: &[Operand], info: &Info) -> Result<String, Failed> {
        let ty = self.ty(info.ty)?;
        let mut made = String::new();
        if let Form::Packed(bits) = &info.form {
            let mut words = Vec::with_capacity(parts.len());
            for (&part, bits) in parts.iter().zip(bits) {
                let (value, own) = self.operand(here, part)?;
                if own.size > 0 {
                    let mask = u64::MAX >> (64 - bits.width.clamp(1, 64));
                    words.push(format!("(((u64)({value}) & {mask}ull) << {})", bits.from));
                }
            }
            return Ok(format!(
                "({ty})({})",
                if words.is_empty() { "0".to_string() } else { words.join(" | ") }
            ));
        }
        if let Form::Vector { .. } = info.form {
            let mut lanes = Vec::with_capacity(parts.len());
            for &part in parts {
                lanes.push(self.operand(here, part)?.0);
            }
            return self.vector_of(info, &lanes);
        }
        let is_array = matches!(info.form, Form::Array { .. });
        let _ = write!(made, "({ty}){}", if is_array { "{{ " } else { "{ " });
        for (index, &part) in parts.iter().enumerate() {
            let (value, own) = self.operand(here, part)?;
            match (own.size, is_array) {
                (0, _) => {}
                (_, true) => _ = write!(made, "{value}, "),
                (_, false) => _ = write!(made, ".f{index} = {value}, "),
            }
        }
        made.push_str(if is_array { "}}" } else { "}" });
        Ok(made)
    }

    /// A union of the type `info` with this variant. `None` for the one that a
    /// value of the payload stands for.
    pub fn variant(&mut self, info: &Info, index: u32, payload: &str, own: &Info) -> Result<Option<String>, Failed> {
        let ty = self.ty(info.ty)?;
        let Form::Union(tags) = &info.form else {
            // Every other byte of a raw union is 0 (spec 10.17.8).
            return Ok(Some(match own.size {
                0 => format!("({{ {ty} made; __builtin_memset(&made, 0, sizeof made); made; }})"),
                size if size == info.size => format!("({ty}){{ .f{index} = {payload} }}"),
                _ => format!(
                    "({{ {ty} made; __builtin_memset(&made, 0, sizeof made); made.f{index} = {payload}; made; }})"
                ),
            }));
        };
        let tag = tags.values[index as usize];
        Ok(match told(info) {
            Some(Told::Whole) => Some(format!("({ty}){tag}ull")),
            Some(Told::Unused { .. }) if tags.none == index => None,
            // No pointer is 0, which C does not know. It would look for `.none` after each `.some`.
            Some(Told::Unused { .. }) => Some(match own.form {
                Form::Thin(_) | Form::Fn => format!("NOT_0(P, own_, {payload})"),
                Form::Wide(_) => format!("NOT_0(S, own_.p, {payload})"),
                _ => payload.to_string(),
            }),
            _ => {
                let is_told = info.layout.as_ref().is_some_and(|layout| {
                    !matches!(layout.tag, Some(crate::types::layout::Tag::Stored { bytes: 0, .. }))
                });
                Some(match (own.size > 0, is_told) {
                    (true, true) => format!("({ty}){{ .v{index} = {{ .t = {tag}ull, .v = {payload} }} }}"),
                    (true, false) => format!("({ty}){{ .v{index} = {{ .v = {payload} }} }}"),
                    (false, _) => format!("({ty}){{ .tag = {tag}ull }}"),
                })
            }
        })
    }

    /// Writes `.none` to `to`, whose payload has a value that stands for it.
    fn store_none(&mut self, here: &Here, out: &mut String, to: PlaceId, info: &Info) -> Result<(), Failed> {
        let Some(Told::Unused { offset, bytes, none }) = told(info) else {
            return Err(self.failed("a union without that variant".to_string()));
        };
        let ty = int(false, bytes);
        if (bytes == info.size) && !matches!(info.form, Form::Struct) {
            let own = self.ty(info.ty)?;
            return self.store(here, out, to, &format!("BITS({own}, ({ty}){none}ull)"));
        }
        let At::Value(place) = self.at(here, to)? else {
            return Err(self.failed("an `Option` in a packed struct".to_string()));
        };
        let _ = writeln!(out, "    AT({ty}, &{place}, {offset}) = ({ty}){none}ull;");
        Ok(())
    }

    /// The tag of the union in `place`, as a value of the type `to`.
    fn tag(&mut self, here: &Here, place: PlaceId, to: &Info) -> Result<String, Failed> {
        let info = here.info(place).clone();
        let ty = self.ty(to.ty)?;
        let Form::Union(tags) = &info.form else {
            return Err(self.failed("the tag of what has none".to_string()));
        };
        Ok(match told(&info) {
            _ if info.size == 0 => format!("({ty}){}ull", tags.values.first().copied().unwrap_or(0)),
            Some(Told::Whole) => format!("({ty}){}", self.read(here, place)?),
            Some(Told::Unused { offset, bytes, none }) => {
                let At::Value(value) = self.at(here, place)? else {
                    return Err(self.failed("an `Option` in a packed struct".to_string()));
                };
                let own = int(false, bytes);
                let (yes, no) = (tags.values[tags.none as usize], tags.values[tags.some as usize]);
                format!("(({ty})((AT({own}, &{value}, {offset}) == ({own}){none}ull) ? {yes}ull : {no}ull))")
            }
            _ => match info.layout.as_ref().and_then(|layout| layout.tag.as_ref()) {
                Some(crate::types::layout::Tag::Stored { bytes: 0, values }) => {
                    format!("({ty}){}ull", values.first().copied().unwrap_or(0))
                }
                _ => format!("({ty}){}.tag", self.read(here, place)?),
            },
        })
    }

    // ---------------------------------------------------------------------
    // Calls

    fn call(
        &mut self,
        here: &Here,
        out: &mut String,
        target: Target,
        args: &[Operand],
        to: PlaceId,
        span: Span,
    ) -> Result<(), Failed> {
        let mut given = Vec::with_capacity(args.len());
        for &arg in args {
            let known = self.known(here, arg)?;
            if let Target::Intrinsic(..) = target {
                given.push(known);
            } else if known.info.size > 0 {
                given.push(known);
            }
        }
        let list = |given: &[Known]| {
            let values: Vec<&str> = given.iter().map(|known| known.value.as_str()).collect();
            values.join(", ")
        };
        let way = match target {
            Target::Code(code) => {
                let context = self.context_of(code)?;
                self.way(code, context.is_empty())
            }
            Target::Foreign(_) => Way::C,
            Target::Dynamic(of) if self.is_c(of.def) => Way::C,
            Target::Pointer { .. } if self.is_c_pointer(given[0].info.ty) => Way::C,
            _ => Way::Shared,
        };
        if !matches!(target, Target::Intrinsic(..)) {
            for known in &mut given {
                known.value = self.passed(std::mem::take(&mut known.value), known.info.ty, way)?;
            }
        }
        let made = match target {
            Target::Code(code) => {
                let mut all = list(&given);
                if self.takes_place(code) {
                    // A call that the compiler wrote is nowhere in the source.
                    let at = match here.file {
                        Some(_) => self.shown_place(here, span),
                        None => "0".to_string(),
                    };
                    all = if all.is_empty() { at } else { format!("{all}, {at}") };
                }
                let context = self.context_of(code)?;
                format!("{}({all})", self.code_for(code, context))
            }
            Target::Foreign(def) => format!("{}({})", self.foreign(def)?, list(&given)),
            Target::Intrinsic(intrinsic, of) => {
                return self.intrinsic(here, out, intrinsic, of, &given, to, span);
            }
            Target::Unknown(def) => return Err(self.failed(format!("`{}`", self.db.path(def)))),
            Target::Later(_) => return Err(self.failed("what only runs at compile time".to_string())),
            Target::Dynamic(of) => {
                let own = given[0].clone();
                let &Form::Object { to: hidden, .. } = &own.info.form else {
                    return Err(self.failed("a method of an `any(...)` that is not behind a pointer".to_string()));
                };
                let (table, word) = self.slot(of, hidden)?;
                let ty = self.fn_ty(here, to, &given[1..], way, true)?;
                let mut all = vec![format!("{}.p", own.value)];
                all.extend(given[1..].iter().map(|known| known.value.clone()));
                format!("(({ty})WORD({}.v[{table}], {word}))({})", own.value, all.join(", "))
            }
            Target::Pointer { by_ref } => {
                let ty = self.fn_ty(here, to, &given[1..], way, false)?;
                let own = &given[0].value;
                let own = if by_ref { format!("(*(P *){own})") } else { own.clone() };
                format!("(({ty}){own})({})", list(&given[1..]))
            }
        };
        let info = here.info(to).clone();
        if info.size == 0 {
            let _ = writeln!(out, "    {made};");
            return Ok(());
        }
        let (own, given) = (self.ty(info.ty)?, self.passed_ty(info.ty, way)?);
        let made = if own == given { made } else { format!("BITS({own}, {made})") };
        self.store(here, out, to, &made)?;
        Ok(())
    }

    /// Whether `ty`, a function type or a reference to one, is `extern "C"`.
    fn is_c_pointer(&self, ty: TyId) -> bool {
        match self.db.types.kind(ty) {
            TyKind::Fn { marks, .. } => marks.abi.is_some(),
            TyKind::Ref { to, .. } => self.is_c_pointer(to),
            _ => false,
        }
    }

    /// The type of a pointer to a function that is called with `given` and whose
    /// result goes to `to`.
    fn fn_ty(
        &mut self,
        here: &Here,
        to: PlaceId,
        given: &[Known],
        way: Way,
        has_object: bool,
    ) -> Result<String, Failed> {
        let ret = self.result(here.info(to).ty, way)?;
        let mut params: Vec<String> = Vec::with_capacity(given.len() + 1);
        if has_object {
            params.push("P".to_string());
        }
        for known in given {
            params.push(self.passed_ty(known.info.ty, way)?.to_string());
        }
        if params.is_empty() {
            params.push("void".to_string());
        }
        Ok(format!("{ret} (*)({})", params.join(", ")))
    }
}

/// `value` as a number of C, before it is given its type.
pub fn number(value: i128) -> String {
    match value {
        // C has no literal for the least number.
        _ if value == i128::from(i64::MIN) => "(-9223372036854775807ll - 1)".to_string(),
        _ if value < 0 => format!("({value}ll)"),
        _ => format!("{value}ull"),
    }
}

fn float(value: f64, size: u64) -> String {
    let (ty, bits) = match size {
        4 => ("f32", u64::from((value as f32).to_bits())),
        _ => ("f64", value.to_bits()),
    };
    match (value.is_finite(), size) {
        // The shortest text that is read as this value.
        (true, 4) => format!("({:e}f)", value as f32),
        (true, _) => format!("({value:e})"),
        (false, 4) => format!("BITS({ty}, {bits}u)"),
        (false, _) => format!("BITS({ty}, {bits}ull)"),
    }
}
