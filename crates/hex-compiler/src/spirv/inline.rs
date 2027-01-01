//! Puts all that an entry point calls into one body, so that nothing is left to call but what the
//! back end does itself.
//!
//! A shader has no recursion, so this ends. It is what makes references work: SPIR-V has no
//! pointer to a value of a thread that goes to another function, unless it is to a whole variable.
//! In one body, what each reference is to is known (`roots`). A driver would do the same, since
//! most GPUs have no stack.
//!
//! The body is one of the MIR, and has a local for each local of each call. What a shader cannot
//! have (spec 14.9.3) is found here, since here is everything that it reaches.

use hex_syntax::{fx::HashMap, index::Idx, list::List, span::Span};

use super::Stop;
use crate::{
    bodies::tree::FnRef,
    db::Db,
    eval::DataId,
    mir::{
        Block, BlockId, Body, CallSlot, Callee, Const, ConstKind, ConstSlot, Exit, Lists, Local, LocalId, Operand,
        Part, Place, PlaceId, Step, Stmt, Tables, TySlot, Value,
        instance::{self, Code, Glue, Instance, Intrinsic, Target},
    },
    source::FileId,
    types::ty::{Arg, TyId, TyKind},
};

/// The body of an entry point, and all that it calls.
pub struct Whole {
    pub body: Body,
    /// What each call does, by its slot
    pub calls: Vec<Act>,
    /// The value of each constant that is more than a number, by its slot
    pub data: Vec<Option<DataId>>,
    /// The call that each statement is of, by its index in the body
    pub calls_of: Vec<CallId>,
    pub chain: Chain,
}

/// What is done by a call that stays one
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Act {
    Intrinsic(Intrinsic),
    /// `Ord::cmp` of two numbers, which are behind its two references
    Order,
    /// Nothing, but it is before code that relies on what an `unsafe` function asks for.
    Promise,
}

/// A call that was put in, in `Chain`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CallId(u32);

struct Call {
    code: Code,
    /// Where it is called, and by which. `None` for the entry point.
    from: Option<(CallId, Span)>,
}

/// Each call that was put in, with the one that it is in
#[derive(Default)]
pub struct Chain(Vec<Call>);

impl Chain {
    /// The entry point
    pub fn first(&self) -> CallId {
        CallId(0)
    }

    /// The call that `call` is in
    pub fn around(&self, call: CallId) -> Option<CallId> {
        self.0[call.0 as usize].from.map(|(around, _)| around)
    }

    fn add(&mut self, code: Code, from: Option<(CallId, Span)>) -> CallId {
        self.0.push(Call { code, from });
        CallId((self.0.len() - 1) as u32)
    }

    /// Where `span` is in `call`. What the compiler wrote is nowhere, so that is where it is
    /// called.
    fn place(&self, db: &Db, call: CallId, span: Span) -> Option<(FileId, Span)> {
        let Call { code, from } = &self.0[call.0 as usize];
        match db.def_of(*code) {
            Some(def) => Some((db.def(def).file, span)),
            None => from.and_then(|(around, span)| self.place(db, around, span)),
        }
    }

    /// Where a check at `span` in `call` is shown: where the function is called, if that is what it
    /// says of itself (`#[at_caller]`).
    pub fn shown(&self, db: &mut Db, call: CallId, span: Span) -> Option<(FileId, Span)> {
        let Call { code, from } = &self.0[call.0 as usize];
        let is_at_caller = matches!(code, Code::Fn(of) if db.has_attr(of.def, "at_caller"));
        match from {
            Some((around, span)) if is_at_caller || db.def_of(*code).is_none() => self.shown(db, *around, *span),
            _ => self.place(db, call, span),
        }
    }

    /// The error `what` at `span` in `call`, with the calls that lead there.
    pub fn error(&self, db: &mut Db, call: CallId, span: Span, what: String) -> Stop {
        let mut place = self.place(db, call, span);
        let mut around = self.0[call.0 as usize].from;
        // An error is where the program can do something about it, and `core` only leads there.
        let mut calls = Vec::new();
        // What the library does that starts the function is the same for every shader.
        let first = self.0.iter().find_map(|call| db.def_of(call.code));
        let library = first.map(|def| db.def(def).package);
        while let Some((next, span)) = around {
            let called = self.place(db, next, span);
            let package = db.def_of(self.0[next.0 as usize].code).map(|def| db.def(def).package);
            if (called != place) && (package != library) {
                calls.extend(called);
            }
            place = place.or(called);
            around = self.0[next.0 as usize].from;
        }
        let (file, span) = place.unwrap_or_else(|| {
            let place = db.place_of(None);
            (place.0, place.1)
        });
        db.late_any(crate::diagnostics::Diagnostic {
            file,
            span,
            kind: crate::diagnostics::DiagnosticKind::Shader(what),
        });
        for (file, span) in calls {
            db.note(file, span, "this is on the way there".to_string());
        }
        Stop::Reported
    }
}

/// A function, or a reference to one, that a local holds for as long as it is there
#[derive(Clone, Copy)]
enum Known {
    Function(Code),
    ToFunction(Code),
}

struct Making {
    stmts: Vec<(Stmt, Span, CallId)>,
    exit: Exit,
    span: Span,
}

struct Inliner<'a> {
    db: &'a mut Db,
    locals: Vec<Local>,
    places: Vec<Place>,
    /// The place that is all of a local
    whole: HashMap<LocalId, PlaceId>,
    blocks: Vec<Making>,
    lists: Lists,
    tables: Tables,
    ty_slots: HashMap<TyId, TySlot>,
    const_slots: HashMap<(Const, Option<DataId>), ConstSlot>,
    calls: Vec<Act>,
    data: Vec<Option<DataId>>,
    /// The function that each constant is which names one
    functions: HashMap<ConstSlot, Code>,
    known: HashMap<LocalId, Known>,
    /// The calls that are being put in, one inside another
    running: Vec<Code>,
    chain: Chain,
}

/// The ids that the parts of one instance have in the whole body
struct Here {
    instance: std::rc::Rc<Instance>,
    call: CallId,
    first_local: usize,
    first_place: usize,
    first_block: usize,
    tys: Vec<TySlot>,
    consts: Vec<ConstSlot>,
}

/// The body of `code`, an entry point, with all that it calls.
pub fn inline(db: &mut Db, code: Code) -> Result<Whole, Stop> {
    let mut inliner = Inliner {
        db,
        locals: Vec::new(),
        places: Vec::new(),
        whole: HashMap::default(),
        blocks: Vec::new(),
        lists: Lists::default(),
        tables: Tables::default(),
        ty_slots: HashMap::default(),
        const_slots: HashMap::default(),
        calls: Vec::new(),
        data: Vec::new(),
        functions: HashMap::default(),
        known: HashMap::default(),
        running: Vec::new(),
        chain: Chain::default(),
    };
    // The result of an entry point, which takes no memory, is the first local, as in any body.
    let void = inliner.db.types.intern(TyKind::Void);
    let result = inliner.local(void);
    let first = inliner.block();
    let call = inliner.chain.add(code, None);
    let result = inliner.whole_of(result);
    let last = inliner.put_in(code, call, &[], result, first)?;
    inliner.blocks[last.index()].exit = Exit::Return;
    Ok(inliner.finish(code))
}

impl Inliner<'_> {
    fn finish(self, code: Code) -> Whole {
        let mut stmts = Vec::new();
        let mut spans = Vec::new();
        let mut calls_of = Vec::new();
        let mut blocks = Vec::with_capacity(self.blocks.len());
        for block in self.blocks {
            let start = stmts.len() as u32;
            for (stmt, span, call) in block.stmts {
                stmts.push(stmt);
                spans.push(span);
                calls_of.push(call);
            }
            let stmts = List::from_parts((start, (stmts.len() as u32) - start));
            blocks.push(Block { stmts, exit: block.exit, span: block.span });
        }
        let owner = match code {
            Code::Fn(FnRef { def, .. }) => crate::mir::Owner::Def(def),
            Code::Closure { id, .. } => crate::mir::Owner::Closure(id),
            Code::Computed { of, index } => crate::mir::Owner::Computed { def: of.def, index },
            Code::Glue(glue) => crate::mir::Owner::Glue(glue),
        };
        let body = Body {
            owner,
            locals: self.locals,
            params: 0,
            places: self.places,
            blocks,
            stmts,
            spans,
            lists: self.lists,
            asms: Vec::new(),
            made: Vec::new(),
            tables: self.tables,
        };
        Whole {
            body,
            calls: self.calls,
            data: self.data,
            calls_of,
            chain: self.chain,
        }
    }

    // ---------------------------------------------------------------------
    // The parts of the whole body

    fn ty(&mut self, ty: TyId) -> TySlot {
        let tys = &mut self.tables.tys;
        *self.ty_slots.entry(ty).or_insert_with(|| {
            tys.push(ty);
            TySlot::from_index(tys.len() - 1)
        })
    }

    fn local(&mut self, ty: TyId) -> LocalId {
        let ty = self.ty(ty);
        self.locals.push(Local {
            name: None,
            ty,
            declared: None,
            mutable: false,
            late: false,
            span: Span::default(),
        });
        LocalId::from_index(self.locals.len() - 1)
    }

    fn whole_of(&mut self, local: LocalId) -> PlaceId {
        if let Some(&known) = self.whole.get(&local) {
            return known;
        }
        let ty = self.locals[local.index()].ty;
        self.places.push(Place { parent: None, step: Step::Local(local), ty });
        let place = PlaceId::from_index(self.places.len() - 1);
        self.whole.insert(local, place);
        place
    }

    fn block(&mut self) -> BlockId {
        self.blocks.push(Making {
            stmts: Vec::new(),
            exit: Exit::Unreachable,
            span: Span::default(),
        });
        BlockId::from_index(self.blocks.len() - 1)
    }

    fn push(&mut self, block: BlockId, stmt: Stmt, span: Span, call: CallId) {
        self.blocks[block.index()].stmts.push((stmt, span, call));
    }

    fn wrong<T>(&mut self, here: &Here, span: Span, what: impl Into<String>) -> Result<T, Stop> {
        Err(self.chain.error(self.db, here.call, span, what.into()))
    }

    fn constant(&mut self, here: &Here, own: Const, span: Span) -> Result<ConstSlot, Stop> {
        let data = match own.kind {
            ConstKind::Item { of, .. } => match instance::resolve(self.db, of) {
                Target::Code(code) => Some(self.value(code)?),
                _ => {
                    let what = format!("a shader cannot have the constant `{}`", self.db.path(of.def));
                    return self.wrong(here, span, what);
                }
            },
            ConstKind::Computed { index, .. } => match self.db.function_of(here.instance.code) {
                Some(of) => Some(self.value(Code::Computed { of, index })?),
                None => return Err(Stop::Mistake("a computed value of no function".to_string())),
            },
            _ => None,
        };
        let slot = ConstSlot::from_index(self.tables.consts.len());
        let known = *self.const_slots.entry((own, data)).or_insert(slot);
        if known == slot {
            self.tables.consts.push(own);
            self.data.push(data);
            let code = match own.kind {
                ConstKind::Fn(of) => match instance::resolve(self.db, of) {
                    Target::Code(code) => Some(code),
                    _ => None,
                },
                ConstKind::Closure(ty) => Some(Code::Glue(Glue::Function(ty))),
                _ => None,
            };
            self.functions.extend(code.map(|code| (slot, code)));
        }
        Ok(known)
    }

    fn value(&mut self, code: Code) -> Result<DataId, Stop> {
        self.db.value_of(code).ok_or(Stop::Reported)
    }

    // ---------------------------------------------------------------------
    // Calls

    /// Puts the body of `code`, called with `args`, after what is in `block`, and gives the block
    /// that comes after it. What it gives goes to `to`.
    fn put_in(
        &mut self,
        code: Code,
        call: CallId,
        args: &[Operand],
        to: PlaceId,
        block: BlockId,
    ) -> Result<BlockId, Stop> {
        hex_syntax::stack::deep(|| self.put_in_here(code, call, args, to, block))
    }

    fn put_in_here(
        &mut self,
        code: Code,
        call: CallId,
        args: &[Operand],
        to: PlaceId,
        block: BlockId,
    ) -> Result<BlockId, Stop> {
        let from = self.chain.0[call.0 as usize].from;
        if self.running.contains(&code) {
            let what = format!(
                "{} calls itself, and a shader has no recursion",
                self.db.show_code(code)
            );
            let (around, span) = from.unwrap_or((call, Span::default()));
            return Err(self.chain.error(self.db, around, span, what));
        }
        let Some(instance) = self.db.instance(code) else { return Err(Stop::Reported) };
        self.running.push(code);
        let body = instance.body();
        let mut here = Here {
            call,
            first_local: self.locals.len(),
            first_place: self.places.len(),
            first_block: self.blocks.len(),
            tys: Vec::with_capacity(instance.tables.tys.len()),
            consts: Vec::with_capacity(instance.tables.consts.len()),
            instance: instance.clone(),
        };
        for &ty in &instance.tables.tys {
            let slot = self.ty(ty);
            here.tys.push(slot);
        }
        for &own in &instance.tables.consts {
            let slot = self.constant(&here, own, body.spans.first().copied().unwrap_or_default())?;
            here.consts.push(slot);
        }
        for own in &body.locals {
            self.locals.push(Local {
                ty: here.tys[own.ty.index()],
                declared: None,
                ..*own
            });
        }
        for own in &body.places {
            let step = match own.step {
                Step::Local(local) => Step::Local(here.local(local)),
                Step::Index(local) => Step::Index(here.local(local)),
                Step::Range { start, end } => Step::Range { start: here.local(start), end: here.local(end) },
                step => step,
            };
            self.places.push(Place {
                parent: own.parent.map(|parent| here.place(parent)),
                step,
                ty: here.tys[own.ty.index()],
            });
            if let (None, Step::Local(local)) = (own.parent, step) {
                let place = PlaceId::from_index(self.places.len() - 1);
                self.whole.entry(local).or_insert(place);
            }
        }
        for own in &body.blocks {
            let id = self.block();
            self.blocks[id.index()].span = own.span;
        }
        for (param, &arg) in body.param_ids().zip(args) {
            let local = here.local(param);
            if !body[param].mutable
                && let Some(known) = self.known_of(arg)
            {
                self.known.insert(local, known);
            }
            let place = self.whole_of(local);
            let span = from.map_or(Span::default(), |(_, span)| span);
            self.push(block, Stmt::Set { to: place, value: Value::Use(arg) }, span, call);
        }
        self.blocks[block.index()].exit = Exit::Goto(here.block(BlockId::from_index(0)));
        self.find_known(&here);

        let after = self.block();
        for id in body.block_ids() {
            let mut now = here.block(id);
            let own = body[id];
            let mut goes_on = true;
            for index in own.stmts.range() {
                match self.stmt(&here, body.stmts[index], body.spans[index], now)? {
                    Some(next) => now = next,
                    None => {
                        goes_on = false;
                        break;
                    }
                }
            }
            let mut exit = match goes_on {
                true => here.exit(self, own.exit),
                false => Exit::Unreachable,
            };
            if exit == Exit::Return {
                let result = self.whole_of(here.local(LocalId::RESULT));
                self.push(
                    now,
                    Stmt::Set { to, value: Value::Use(Operand::Move(result)) },
                    own.span,
                    call,
                );
                exit = Exit::Goto(after);
            }
            self.blocks[now.index()].exit = exit;
        }
        self.running.pop();
        Ok(after)
    }
    /// Adds `stmt` to `block`, and gives the block that comes after it: `None` when nothing does,
    /// as after a trap.
    fn stmt(&mut self, here: &Here, stmt: Stmt, span: Span, block: BlockId) -> Result<Option<BlockId>, Stop> {
        let body = here.instance.body();
        let own = match stmt {
            Stmt::Set { to, value } => Stmt::Set {
                to: here.place(to),
                value: self.value_in(here, value),
            },
            Stmt::Bounds(place) => Stmt::Bounds(here.place(place)),
            // The checks are done, and nothing at run time needs these.
            Stmt::End(_) | Stmt::Use(_) => return Ok(Some(block)),
            Stmt::Asm(asm) => {
                let what = format!(
                    "a shader cannot have an assembly block for `{}`; choose one with `comptime if` on \
                     `core::target::ARCH`",
                    body.asms[asm.index()].block.isa.name()
                );
                return self.wrong(here, span, what);
            }
            Stmt::Drop(parts) => {
                let mut block = block;
                for &part in &body[parts] {
                    block = self.drop_part(here, part, span, block)?;
                }
                return Ok(Some(block));
            }
            Stmt::Call { to, callee, args } => {
                let args: Vec<Operand> = body[args].iter().map(|&arg| here.operand(arg)).collect();
                return self.call(here, callee, args, here.place(to), span, block);
            }
        };
        self.push(block, own, span, here.call);
        Ok(Some(block))
    }

    fn value_in(&mut self, here: &Here, value: Value) -> Value {
        let own = |operand: Operand| here.operand(operand);
        match value {
            Value::Use(a) => Value::Use(own(a)),
            Value::Borrow { mutable, place, .. } => Value::Borrow {
                mutable,
                place: here.place(place),
                only: List::EMPTY,
            },
            Value::Address { mutable, place } => Value::Address { mutable, place: here.place(place) },
            Value::Unary(op, a) => Value::Unary(op, own(a)),
            Value::Binary(op, a, b) => Value::Binary(op, own(a), own(b)),
            Value::Convert(how, a) => Value::Convert(how, own(a)),
            Value::Build(parts) => {
                let parts: Vec<Operand> = here.instance.body()[parts].iter().map(|&part| own(part)).collect();
                Value::Build(self.lists.operands.alloc(&parts))
            }
            Value::Variant { index, payload } => Value::Variant { index, payload: own(payload) },
            Value::Repeat { value, count } => Value::Repeat {
                value: own(value),
                count: here.consts[count.index()],
            },
            Value::Tag(place) => Value::Tag(here.place(place)),
            Value::Len(place) => Value::Len(here.place(place)),
            Value::TypeOf(place) => Value::TypeOf(here.place(place)),
        }
    }

    /// The call `callee` with `args`, whose result goes to `to`
    fn call(
        &mut self,
        here: &Here,
        callee: CallSlot,
        args: Vec<Operand>,
        to: PlaceId,
        span: Span,
        block: BlockId,
    ) -> Result<Option<BlockId>, Stop> {
        let target = here.instance.target(callee);
        if let Target::Code(Code::Fn(of)) | Target::Intrinsic(_, of) = target
            && self.db.signature(of.def).marks.is_unsafe
        {
            self.act(here, Act::Promise, of, &[], to, span, block);
        }
        let (code, args) = match target {
            Target::Code(code) => (code, args),
            Target::Intrinsic(intrinsic, of) => {
                self.act(here, Act::Intrinsic(intrinsic), of, &args, to, span, block);
                return Ok(match intrinsic {
                    Intrinsic::Panic
                    | Intrinsic::ShaderReport
                    | Intrinsic::ShaderLeave
                    | Intrinsic::OutOfBounds
                    | Intrinsic::CharBoundary
                    | Intrinsic::OutOfMemory
                    | Intrinsic::Overflow
                    | Intrinsic::Unreachable => None,
                    _ => Some(block),
                });
            }
            Target::Pointer { by_ref } => {
                let known = match (self.known_of(args[0]), by_ref) {
                    (Some(Known::Function(code)), false) | (Some(Known::ToFunction(code)), true) => code,
                    _ => {
                        return self.wrong(
                            here,
                            span,
                            "a shader cannot call a function that is only known as it runs; give it as a `comptime` \
                             parameter",
                        );
                    }
                };
                (known, args[1..].to_vec())
            }
            Target::Dynamic(of) => {
                let what = format!("a shader cannot call `{}` through an `any(...)`", self.db.path(of.def));
                return self.wrong(here, span, what);
            }
            Target::Foreign(def) => {
                let what = format!(
                    "a shader cannot call `{}`, which is not written in Hexlang",
                    self.db.path(def)
                );
                return self.wrong(here, span, what);
            }
            Target::Unknown(def) => {
                let what = format!("nothing runs for the call of `{}`", self.db.path(def));
                return self.wrong(here, span, what);
            }
            Target::Later(_) => return Err(Stop::Mistake("a call that only runs at compile time".to_string())),
        };
        if let Code::Glue(Glue::Method(of)) = code
            && self.is_order_of_numbers(of)
        {
            self.act(here, Act::Order, of, &args, to, span, block);
            return Ok(Some(block));
        }
        let call = self.chain.add(code, Some((here.call, span)));
        self.put_in(code, call, &args, to, block).map(Some)
    }

    /// Whether `of` is `Ord::cmp` for integers, or for what is compared as one. Generic code
    /// compares by it, and it is much shorter as one value than with a path for each.
    fn is_order_of_numbers(&self, of: FnRef) -> bool {
        let Some(ty) = self.db.types.list(of.args).first().copied().and_then(Arg::as_ty) else {
            return false;
        };
        let kind = self.db.types.kind(self.db.types.base(ty));
        matches!(
            kind,
            TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Bool | TyKind::Char
        ) && (self.db.path(of.def) == "core::cmp::Ord::cmp")
    }

    /// Adds a call that stays one (`Whole::calls`).
    #[allow(clippy::too_many_arguments)]
    fn act(&mut self, here: &Here, act: Act, of: FnRef, args: &[Operand], to: PlaceId, span: Span, block: BlockId) {
        self.tables.calls.push(Callee::Fn(of));
        self.calls.push(act);
        let callee = CallSlot::from_index(self.calls.len() - 1);
        let args = self.lists.operands.alloc(args);
        self.push(block, Stmt::Call { to, callee, args }, span, here.call);
    }

    fn drop_part(&mut self, here: &Here, part: Part, span: Span, block: BlockId) -> Result<BlockId, Stop> {
        let place = match part {
            Part::Value(place) => here.place(place),
            Part::Block(_) => return self.wrong(here, span, "a shader has no heap, and this frees a block of it"),
        };
        let ty = self.tables[self.places[place.index()].ty];
        if !self.db.drops(ty) {
            return Ok(block);
        }
        let code = Code::Glue(Glue::Drop(ty));
        let Some(instance) = self.db.instance(code) else { return Err(Stop::Reported) };
        let pointer = instance.tables[instance.body().locals[1].ty];
        let pointer = self.local(pointer);
        let pointer = self.whole_of(pointer);
        self.push(
            block,
            Stmt::Set {
                to: pointer,
                value: Value::Address { mutable: true, place },
            },
            span,
            here.call,
        );
        let void = self.db.types.intern(TyKind::Void);
        let result = self.local(void);
        let result = self.whole_of(result);
        let call = self.chain.add(code, Some((here.call, span)));
        self.put_in(code, call, &[Operand::Move(pointer)], result, block)
    }

    // ---------------------------------------------------------------------
    // Functions as values

    /// The function that `operand` is, or is a reference to, when it is always the same one
    fn known_of(&self, operand: Operand) -> Option<Known> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => match self.places[place.index()] {
                Place { parent: None, step: Step::Local(local), .. } => self.known.get(&local).copied(),
                Place { parent: Some(parent), step: Step::Deref, .. } => match self.known_of(Operand::Copy(parent)) {
                    Some(Known::ToFunction(code)) => Some(Known::Function(code)),
                    _ => None,
                },
                _ => None,
            },
            Operand::Const(slot) => {
                let own = self.tables[slot];
                match own.kind {
                    ConstKind::Fn(_) | ConstKind::Closure(_) => self.functions.get(&slot).copied().map(Known::Function),
                    ConstKind::Item { by_ref, .. } | ConstKind::Computed { by_ref, .. } => {
                        let code = self.db.code_at(self.data[slot.index()]?.into())?;
                        Some(if by_ref { Known::ToFunction(code) } else { Known::Function(code) })
                    }
                    _ => None,
                }
            }
        }
    }

    /// Finds the locals of the instance that hold one function for as long as they are there: those
    /// that are only written once.
    fn find_known(&mut self, here: &Here) {
        let instance = here.instance.clone();
        let body = instance.body();
        let is_function = |inliner: &Self, ty: TyId| match inliner.db.types.kind(ty) {
            TyKind::Fn { .. } => true,
            TyKind::Ref { to, .. } => matches!(inliner.db.types.kind(to), TyKind::Fn { .. }),
            _ => false,
        };
        if !instance.tables.tys.iter().any(|&ty| is_function(self, ty)) {
            return;
        }
        let mut written = vec![0; body.locals.len()];
        for &stmt in &body.stmts {
            let (Stmt::Set { to, .. } | Stmt::Call { to, .. }) = stmt else { continue };
            if let (None, Step::Local(local)) = (body[to].parent, body[to].step) {
                written[local.index()] += 1;
            }
        }
        for &stmt in &body.stmts {
            let Stmt::Set { to, value } = stmt else { continue };
            let (None, Step::Local(local)) = (body[to].parent, body[to].step) else { continue };
            if (written[local.index()] != 1) || (1..=body.params).contains(&local.index()) {
                continue;
            }
            let known = match value {
                Value::Use(operand) => self.known_of(here.operand(operand)),
                Value::Borrow { place, .. } => match self.known_of(Operand::Copy(here.place(place))) {
                    Some(Known::Function(code)) => Some(Known::ToFunction(code)),
                    _ => None,
                },
                _ => None,
            };
            if let Some(known) = known {
                self.known.insert(here.local(local), known);
            }
        }
    }
}

impl Here {
    fn local(&self, local: LocalId) -> LocalId {
        LocalId::from_index(self.first_local + local.index())
    }

    fn place(&self, place: PlaceId) -> PlaceId {
        PlaceId::from_index(self.first_place + place.index())
    }

    fn block(&self, block: BlockId) -> BlockId {
        BlockId::from_index(self.first_block + block.index())
    }

    fn operand(&self, operand: Operand) -> Operand {
        match operand {
            Operand::Copy(place) => Operand::Copy(self.place(place)),
            Operand::Move(place) => Operand::Move(self.place(place)),
            Operand::Const(slot) => Operand::Const(self.consts[slot.index()]),
        }
    }

    fn exit(&self, inliner: &mut Inliner, exit: Exit) -> Exit {
        match exit {
            Exit::Goto(to) => Exit::Goto(self.block(to)),
            Exit::Switch { on, cases, otherwise } => {
                let own = &self.instance.body()[cases];
                let cases: Vec<(i128, BlockId)> = own.iter().map(|&(case, to)| (case, self.block(to))).collect();
                Exit::Switch {
                    on: self.operand(on),
                    cases: inliner.lists.cases.alloc(&cases),
                    otherwise: self.block(otherwise),
                }
            }
            Exit::Return | Exit::Unreachable => exit,
        }
    }
}
