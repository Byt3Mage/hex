//! Statements and calls.

use std::rc::Rc;

use hex_syntax::{index::Idx, list::List, span::Span, stack};

use super::{
    Base, Block, Limits, Pointer, Run, Stop, Undefined, Why,
    info::{self, Info, Ready},
    values::{Given, Meta},
};
use crate::{
    bodies::tree::FnRef,
    db::Db,
    mir::{
        CallSlot, Exit, LocalId, Operand, Part, PlaceId, Step, Stmt, Trap,
        instance::{self, Code, Glue, Target},
    },
    resolve::DefId,
    source::FileId,
    types::ty::{Arg, TyId},
};

pub struct Machine<'a> {
    pub db: &'a mut Db,
    /// The locals of every call that runs, those of the innermost last.
    pub slots: Vec<Slot>,
    /// How many of `slots` are used. The others keep their memory for the next
    /// call.
    pub used: usize,
    pub heap: Vec<HeapBlock>,
    pub limits: Limits,
    /// How much of the limits is taken.
    pub taken: Limits,
    /// The code of each call that runs, outermost first, and the statement that
    /// it is at. They stay as they are when one stops.
    pub calls: Vec<(Code, Span)>,
    /// The text of the note that is being written.
    pub note: String,
}

#[derive(Default)]
pub struct Slot {
    pub block: Block,
    /// How many locals it was for that have ended.
    pub uses: u32,
}

pub struct HeapBlock {
    pub block: Block,
    pub state: HeapState,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HeapState {
    Live,
    Freed,
    /// It becomes static data that holds a value of this type.
    Kept(TyId),
}

/// The call that runs.
pub struct Here {
    pub ready: Rc<Ready>,
    /// The slot of its first local, its result.
    pub base: usize,
}

impl Here {
    pub fn info(&self, place: PlaceId) -> &Info {
        &self.ready.infos[self.ready.instance.body()[place].ty.index()]
    }
}

impl<'a> Machine<'a> {
    pub fn new(db: &'a mut Db) -> Machine<'a> {
        let limits = db.eval.limits;
        Machine {
            db,
            slots: Vec::new(),
            used: 0,
            heap: Vec::new(),
            limits,
            taken: Limits { steps: 0, calls: 0, bytes: 0 },
            calls: Vec::new(),
            note: String::new(),
        }
    }

    pub fn info(&mut self, ty: TyId) -> Run<Rc<Info>> {
        info::info(self.db, ty)
    }

    /// Runs `code`, which takes nothing, and leaves its result in the first
    /// slot of what is given back.
    pub fn run_whole(&mut self, code: Code) -> Run<Here> {
        let ready = info::ready(self.db, code)?;
        let base = self.enter(&ready)?;
        let here = Here { ready, base };
        self.run(&here)?;
        Ok(here)
    }

    // ---------------------------------------------------------------------
    // Memory

    /// Counts `bytes` more that are used, when there are so many left.
    pub fn take_bytes(&mut self, bytes: usize) -> bool {
        let fits = bytes <= (self.limits.bytes - self.taken.bytes);
        if fits {
            self.taken.bytes += bytes;
        }
        fits
    }

    /// A slot for a value of the type.
    pub fn new_slot(&mut self, info: &Info) -> Run<usize> {
        let size = usize::try_from(info.size).unwrap_or(usize::MAX);
        if !self.take_bytes(size) {
            return Err(Why::OutOfMemory.into());
        }
        if self.used == self.slots.len() {
            self.slots.push(Slot::default());
        }
        self.slots[self.used].block.reset(size, info.align);
        self.used += 1;
        Ok(self.used - 1)
    }

    /// Ends every slot from `base` on.
    pub fn free_slots(&mut self, base: usize) {
        for slot in &mut self.slots[base..self.used] {
            slot.uses += 1;
            self.taken.bytes -= slot.block.bytes.len();
        }
        self.used = base;
    }

    pub fn slot_pointer(&self, slot: usize) -> Pointer {
        Pointer::to(Base::Local { slot: slot as u32, uses: self.slots[slot].uses })
    }

    // ---------------------------------------------------------------------
    // Bodies

    /// Makes the locals of a call of `ready`.
    fn enter(&mut self, ready: &Ready) -> Run<usize> {
        let base = self.used;
        for local in 0..ready.instance.body().locals.len() {
            self.new_slot(ready.local(local))?;
        }
        Ok(base)
    }

    /// Runs the call `here`, whose arguments are in their slots, up to its end.
    fn run(&mut self, here: &Here) -> Run<()> {
        if self.taken.calls >= self.limits.calls {
            return Err(Why::Calls(self.limits.calls).into());
        }
        self.taken.calls += 1;
        self.calls.push((here.ready.instance.code, Span::default()));
        stack::deep(|| self.blocks(here))?;
        self.calls.pop();
        self.taken.calls -= 1;
        Ok(())
    }

    fn blocks(&mut self, here: &Here) -> Run<()> {
        let body = here.ready.instance.body();
        let mut block = &body.blocks[0];
        loop {
            for index in block.stmts.range() {
                self.step(body.spans[index])?;
                self.stmt(here, body.stmts[index])?;
            }
            self.step(block.span)?;
            match self.exit(here, block.exit)? {
                Some(to) => block = &body[to],
                None => return Ok(()),
            }
        }
    }

    /// Counts the step at `span`.
    fn step(&mut self, span: Span) -> Run<()> {
        if let Some((_, at)) = self.calls.last_mut() {
            *at = span;
        }
        self.taken.steps += 1;
        match self.taken.steps > self.limits.steps {
            true => Err(Why::Steps(self.limits.steps).into()),
            false => Ok(()),
        }
    }

    /// Where in the program the innermost call is, and whether that is in the
    /// code that was to be run. What is in `core` counts as its caller's (spec
    /// 12.5.2).
    pub fn at(&self) -> Option<(FileId, Span, bool)> {
        self.calls.iter().enumerate().rev().find_map(|(index, &(code, span))| {
            let def = self.db.def(self.db.def_of(code)?);
            let counts = (index == 0) || (def.package != Db::CORE);
            counts.then_some((def.file, span, index == 0))
        })
    }

    fn exit(&mut self, here: &Here, exit: Exit) -> Run<Option<crate::mir::BlockId>> {
        Ok(match exit {
            Exit::Goto(to) => Some(to),
            Exit::Switch { on, cases, otherwise } => {
                let value = self.number_of(here, on)?;
                let cases = &here.ready.instance.body()[cases];
                let found = cases.iter().find(|&&(case, _)| case == value);
                Some(found.map_or(otherwise, |&(_, to)| to))
            }
            Exit::Return => None,
            Exit::Trap(trap) => {
                return Err(Stop::Why(match trap {
                    Trap::Overflow => Why::Overflow,
                    Trap::Bounds => Why::Bounds,
                    Trap::CharBoundary => Why::CharBoundary,
                    Trap::OutOfMemory => Why::OutOfMemory,
                    Trap::DivideByZero => Why::DivideByZero,
                    Trap::Panic => Why::Panic(String::new()),
                }));
            }
            Exit::Unreachable => return Err(Undefined::Unreachable.into()),
        })
    }

    fn stmt(&mut self, here: &Here, stmt: Stmt) -> Run<()> {
        match stmt {
            Stmt::Set { to, value } => self.set(here, to, value),
            Stmt::Call { to, callee, args } => self.call(here, to, callee, args),
            Stmt::Drop(parts) => {
                for &part in &here.ready.instance.body()[parts] {
                    self.drop_part(here, part)?;
                }
                Ok(())
            }
            Stmt::Bounds(place) => self.bounds(here, place),
            Stmt::End(local) => {
                let slot = &mut self.slots[here.base + local.index()];
                slot.uses += 1;
                let size = slot.block.bytes.len();
                slot.block.forget(0, size);
                Ok(())
            }
            // The checkers are done.
            Stmt::Use(_) => Ok(()),
            Stmt::Asm(_) => Err(Why::Assembly.into()),
        }
    }

    /// Checks the last step of `place`.
    fn bounds(&mut self, here: &Here, place: PlaceId) -> Run<()> {
        let body = here.ready.instance.body();
        let Some(parent) = body[place].parent else { return Ok(()) };
        let len = self.len(here, parent)?;
        match body[place].step {
            Step::Index(index) => {
                let index = self.index(here, index)?;
                match index < len {
                    true => Ok(()),
                    false => Err(Why::Index { index, len }.into()),
                }
            }
            Step::FromStart(index) => match u64::from(index) < len {
                true => Ok(()),
                false => Err(Why::Index { index: index.into(), len }.into()),
            },
            Step::Range { start, end } => {
                let (start, end) = (self.index(here, start)?, self.index(here, end)?);
                if (start > end) || (end > len) {
                    return Err(Why::Range { start, end, len }.into());
                }
                if let info::Form::Str = here.info(parent).form {
                    let whole = self.place(here, parent)?;
                    for at in [start, end] {
                        if at < len {
                            let byte = self.read_number(whole.pointer.plus(at), 1, 1)?;
                            // Every byte of a character but its first starts so.
                            if (byte & 0xc0) == 0x80 {
                                return Err(Why::CharBoundary.into());
                            }
                        }
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    // ---------------------------------------------------------------------
    // Drops

    fn drop_part(&mut self, here: &Here, part: Part) -> Run<()> {
        match part {
            Part::Value(place) => {
                let info = here.info(place);
                if !self.db.drops(info.ty) {
                    return Ok(());
                }
                let found = self.place(here, place)?;
                match found.meta {
                    Meta::Object(ty) => match self.db.drops(ty) {
                        true => self.run_glue(Glue::Drop(ty), Given::One(found.pointer)),
                        false => Ok(()),
                    },
                    Meta::Len(_) => self.run_glue(Glue::Drop(info.ty), Given::Two(found.pointer, found.meta)),
                    Meta::None => self.run_glue(Glue::Drop(info.ty), Given::One(found.pointer)),
                }
            }
            Part::Block(place) => {
                let info = here.info(place);
                let own = self.place(here, place)?;
                let (pointer, meta) = self.read_wide(own.pointer, info)?;
                let (size, align) = self.size_of(info, meta)?;
                match size {
                    0 => Ok(()),
                    _ => self.free(pointer, size, align),
                }
            }
        }
    }

    fn run_glue(&mut self, glue: Glue, given: Given) -> Run<()> {
        let ready = info::ready(self.db, Code::Glue(glue))?;
        let base = self.enter(&ready)?;
        let to = self.slot_pointer(base + 1);
        self.store(to, ready.local(1), given)?;
        self.run(&Here { ready, base })?;
        self.free_slots(base);
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Calls

    fn call(&mut self, here: &Here, to: PlaceId, callee: CallSlot, args: List<Operand>) -> Run<()> {
        let args = &here.ready.instance.body()[args];
        let target = here.ready.instance.target(callee);
        self.call_target(here, target, None, args, to)
    }

    /// Calls `target` with `first`, when there is one, and then `args`.
    pub fn call_target(
        &mut self,
        here: &Here,
        target: Target,
        first: Option<Given>,
        args: &[Operand],
        to: PlaceId,
    ) -> Run<()> {
        match target {
            Target::Code(code) => self.call_code(here, code, first, args, to),
            Target::Intrinsic(intrinsic, of) => self.intrinsic(here, intrinsic, of, args, to),
            Target::Foreign(def) => Err(Why::Foreign(self.db.name_of(def)).into()),
            Target::Later(what) => self.later(here, what, args, to),
            Target::Unknown(def) => Err(Why::NotYet(self.db.path(def)).into()),
            Target::Dynamic(of) => {
                let Some((&own, rest)) = args.split_first() else { return Err(Stop::Failed) };
                let Given::Two(pointer, Meta::Object(ty)) = self.operand(here, own)?.0 else {
                    return Err(Why::NotYet(self.db.path(of.def)).into());
                };
                let target = self.method_of(of, ty);
                self.call_target(here, target, Some(Given::One(pointer)), rest, to)
            }
            Target::Pointer { by_ref } => {
                let Some((&own, rest)) = args.split_first() else { return Err(Stop::Failed) };
                let Given::One(mut pointer) = self.operand(here, own)?.0 else { return Err(Stop::Failed) };
                if by_ref {
                    pointer = self.read_pointer(pointer)?;
                }
                match pointer.base {
                    Some(Base::Fn(code)) if pointer.at == 0 => {
                        let code = self.db.code(code);
                        self.call_code(here, code, None, rest, to)
                    }
                    Some(Base::Foreign(def)) => Err(Why::Foreign(self.db.name_of(def)).into()),
                    _ => Err(Undefined::WrongFunction.into()),
                }
            }
        }
    }

    /// What `of`, a method of an `any(...)`, is for the type `ty` that it hides.
    fn method_of(&mut self, of: FnRef, ty: TyId) -> Target {
        if let Some(&known) = self.db.eval.dynamic.get(&(of, ty)) {
            return known;
        }
        let mut args = self.db.types.list(of.args).to_vec();
        args[0] = Arg::Ty(ty);
        let args = self.db.types.list_of(&args);
        let target = instance::resolve(self.db, FnRef { def: of.def, args });
        self.db.eval.dynamic.insert((of, ty), target);
        target
    }

    fn call_code(&mut self, here: &Here, code: Code, first: Option<Given>, args: &[Operand], to: PlaceId) -> Run<()> {
        if !self.db.eval.ready.contains_key(&code)
            && let Some((file, span, _)) = self.at()
        {
            self.db.use_at(code, (file, span));
        }
        let ready = info::ready(self.db, code)?;
        let base = self.enter(&ready)?;
        let params = ready.instance.body().params;
        let from = usize::from(first.is_some());
        if params != (from + args.len()) {
            return Err(Undefined::WrongFunction.into());
        }
        if let Some(first) = first {
            self.store(self.slot_pointer(base + 1), ready.local(1), first)?;
        }
        for (index, &arg) in args.iter().enumerate() {
            let param = index + from + 1;
            let (given, info) = self.operand(here, arg)?;
            let own = ready.local(param);
            if own.size != info.size {
                return Err(Undefined::WrongFunction.into());
            }
            self.store(self.slot_pointer(base + param), own, given)?;
        }
        let call = Here { ready, base };
        self.run(&call)?;
        let info = call.ready.local(LocalId::RESULT.index());
        if info.size > 0 {
            if here.info(to).size != info.size {
                return Err(Undefined::WrongFunction.into());
            }
            let given = self.load(self.slot_pointer(base), info)?;
            let to = self.place(here, to)?;
            self.store_in(to, info, given)?;
        }
        self.free_slots(base);
        Ok(())
    }

    /// The code of the function that `here` is of, as the place where a
    /// `comptime` expression is.
    pub fn around(&self, here: &Here) -> FnRef {
        let of = self.db.function_of(here.ready.instance.code);
        of.expect("the compiler writes no `comptime`")
    }

    pub fn static_data(&mut self, def: DefId) -> Run<super::DataId> {
        self.db.const_data(def).ok_or(Stop::Failed)
    }
}
