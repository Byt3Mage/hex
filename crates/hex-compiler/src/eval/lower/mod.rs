//! Makes the code of a body from its MIR, in one pass (`code`).
//!
//! - `mod`: the body, its statements, and how each block ends.
//! - `places`: where values are, and how they are read and written.
//! - `values`: what a `Set` writes.
//! - `calls`: calls, drops, and the operations of `core`.
//!
//! Each statement becomes a few instructions of its own. What it computes on the way is in
//! registers after those of the locals, which the next statement uses again.
//!
//! What is no error until it runs, such as a call of a foreign function, becomes an
//! instruction that fails.

mod calls;
mod places;
mod values;

use std::rc::Rc;

use hex_syntax::{index::Idx, span::Span};

use super::{
    Run, Stop, Undefined, Why,
    code::{Block, Class, Compiled, Failure, Kind, Op, R, Switch},
    homes::{Home, Homes, homes, roots},
    info::{self, Bits, Form, Info, Tags},
    pointer::Pointer,
};
use crate::{
    db::Db,
    mir::{
        BlockId, Exit, LocalId, PlaceId, Step, Stmt,
        instance::{Code, Instance},
    },
    types::ty::TyId,
};

type Lowered<T> = Result<T, Failure>;

/// The most registers that a body has.
const MOST: usize = 65_000;

/// Where a value is.
#[derive(Clone, Copy, Debug)]
enum Loc {
    /// It has no bytes.
    Nothing,
    Registers(R),
    /// In the call's own memory. With a block, that is where it starts.
    Own {
        at: u64,
        block: Option<(u32, u64)>,
    },
    /// In what comes after that.
    Next(u64),
    /// So many bytes after where a pointer is to.
    Behind {
        pointer: R,
        at: u64,
    },
}

#[derive(Clone, Copy, Debug)]
struct Spot {
    loc: Loc,
    /// The length of a slice or a `str`, or the type that an `any(...)` hides
    meta: Option<R>,
    /// It is these bits of the integer there, of so many bytes.
    bits: Option<(Bits, u64)>,
}

impl Spot {
    fn at(loc: Loc) -> Spot {
        Spot { loc, meta: None, bits: None }
    }

    fn plus(self, by: u64) -> Spot {
        Spot::at(match self.loc {
            Loc::Own { at, block } => Loc::Own { at: at.saturating_add(by), block },
            Loc::Behind { pointer, at } => Loc::Behind { pointer, at: at.wrapping_add(by) },
            Loc::Next(at) => Loc::Next(at.saturating_add(by)),
            loc @ (Loc::Nothing | Loc::Registers(_)) => loc,
        })
    }
}

/// A value that a statement has
#[derive(Clone, Copy, Debug)]
enum Got {
    Nothing,
    /// In as many registers as its class has
    Words(R),
    /// In memory, from which it may be moved
    Memory(Spot, bool),
}

struct Lower<'a> {
    db: &'a mut Db,
    instance: &'a Instance,
    infos: &'a [Rc<Info>],
    homes: Homes,
    roots: Vec<Option<LocalId>>,
    out: Compiled,
    /// The first register that is free
    next: usize,
    /// Where the memory starts that is free
    free: u64,
    room: u64,
    /// The instruction that the statement starts with
    start: usize,
    /// The places of this block whose last step was checked.
    checked: Vec<PlaceId>,
    /// The first instruction of each block
    starts: Vec<u32>,
    /// The instructions that go to a block
    jumps: Vec<(usize, BlockId)>,
}

/// The code of `code`.
pub fn lower(db: &mut Db, code: Code) -> Run<Compiled> {
    let instance = db.instance(code).ok_or(Stop::Failed)?;
    let mut infos = Vec::with_capacity(instance.tables.tys.len());
    for &ty in &instance.tables.tys {
        infos.push(info::info(db, ty)?);
    }
    let body = instance.body();
    let locals: Vec<&Info> = body.locals.iter().map(|local| &*infos[local.ty.index()]).collect();
    let homes = homes(db, body, &locals, |place| infos[body[place].ty.index()].ty);
    let blocks = homes.blocks.iter().map(|&local| {
        let info = locals[local.index()];
        let Home::Memory { at, .. } = homes.locals[local.index()] else { unreachable!("it is in memory") };
        Block {
            at: near(at),
            size: info.size as usize,
            align: info.align,
        }
    });
    let given_start = homes.given.get(1).map_or(homes.given_end, |&(_, at)| at);
    let out = Compiled {
        code,
        ops: Vec::with_capacity(body.stmts.len() * 2),
        shape: locals[..=body.params].iter().map(|info| Class::of(info)).collect(),
        result: infos[body.locals[0].ty.index()].clone(),
        registers: 0,
        room: [0, 0],
        given: room(given_start)..room(homes.given_end),
        first_block: homes.registers as R,
        blocks: blocks.collect(),
        words: Vec::new(),
        computed: Vec::new(),
        memory: Vec::new(),
        copies: Vec::new(),
        repeats: Vec::new(),
        switches: Vec::new(),
        calls: Vec::new(),
        laters: Vec::new(),
        cores: Vec::new(),
        fails: Vec::new(),
        spans: Vec::new(),
        types: Vec::new(),
    };
    let mut lower = Lower {
        db,
        instance: &instance,
        infos: &infos,
        roots: roots(body),
        out,
        next: 0,
        free: 0,
        room: homes.room,
        homes,
        start: 0,
        checked: Vec::new(),
        starts: Vec::with_capacity(body.blocks.len()),
        jumps: Vec::new(),
    };
    lower.body();
    let mut out = lower.out;
    out.room[0] = room(lower.room);
    if out.registers > MOST {
        return Err(Why::NotYet(db.show_code(code)).into());
    }
    Ok(out)
}

/// `at` as an instruction has it. What is further is in no call that fits in memory.
fn near(at: u64) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

fn room(size: u64) -> usize {
    usize::try_from(size.next_multiple_of(8)).unwrap_or(usize::MAX)
}

fn failure(stop: Stop) -> Failure {
    match stop {
        Stop::Why(why) => Failure::Why(why),
        Stop::Failed => Failure::Reported,
    }
}

/// The kind of integer that the tag of a union is.
fn tag_kind(tags: &Tags) -> Kind {
    Kind::int(tags.signed, tags.bits)
}

impl<'a> Lower<'a> {
    // ---------------------------------------------------------------------
    // The body

    fn body(&mut self) {
        let instance = self.instance;
        let body = instance.body();
        self.begin(body.blocks[0].span);
        // A parameter that a pointer is to moves to its memory.
        for index in 1..=body.params {
            let info = &self.infos[body.locals[index].ty.index()];
            if (Class::of(info).words() > 0)
                && let Home::Memory { .. } = self.homes.locals[index]
            {
                let to = self.home(LocalId::from_index(index));
                let (from, _) = self.homes.given[index];
                self.or_fail(|this| this.store(to, info, Got::Words(from as R)));
            }
        }
        for (index, block) in body.blocks.iter().enumerate() {
            self.starts.push(self.out.ops.len() as u32);
            self.checked.clear();
            let first = block.stmts.range().start;
            self.begin(
                body.spans
                    .get(first)
                    .copied()
                    .filter(|_| !block.stmts.is_empty())
                    .unwrap_or(block.span),
            );
            self.emit(Op::Steps(block.stmts.len() as u32 + 1));
            for at in block.stmts.range() {
                self.begin(body.spans[at]);
                self.or_fail(|this| this.stmt(body.stmts[at]));
            }
            self.begin(block.span);
            self.or_fail(|this| this.exit(block.exit, index));
        }
        for &(at, to) in &self.jumps {
            let to = self.starts[to.index()];
            match &mut self.out.ops[at] {
                Op::Goto(own) | Op::If(_, own) | Op::IfNot(_, own) => *own = to,
                _ => unreachable!("only these go to a block"),
            }
        }
        for switch in &mut self.out.switches {
            for to in switch.cases.iter_mut().map(|(_, to)| to).chain([&mut switch.otherwise]) {
                *to = self.starts[*to as usize];
            }
        }
    }

    /// Starts what is from `span`.
    fn begin(&mut self, span: Span) {
        self.next = self.homes.registers + self.homes.blocks.len();
        self.out.registers = self.out.registers.max(self.next);
        self.free = self.homes.room;
        self.start = self.out.ops.len();
        let at = self.start as u32;
        match self.out.spans.last_mut() {
            Some((_, last)) if *last == span => {}
            Some((first, last)) if *first == at => *last = span,
            _ => self.out.spans.push((at, span)),
        }
    }

    /// Runs `f`, and writes an instruction that fails where that does.
    fn or_fail(&mut self, f: impl FnOnce(&mut Self) -> Lowered<()>) {
        if let Err(failure) = f(self) {
            self.out.fails.push(failure);
            self.emit(Op::Fail(self.out.fails.len() as u32 - 1));
        }
    }

    fn emit(&mut self, op: Op) {
        self.out.ops.push(op);
    }

    /// Writes an instruction that may find what is no value of `ty`.
    fn emit_typed(&mut self, op: Op, ty: TyId) {
        self.out.types.push((self.out.ops.len() as u32, ty));
        self.emit(op);
    }

    /// The first of so many registers that are free
    fn temp(&mut self, words: usize) -> R {
        let first = self.next.min(MOST);
        self.next += words;
        self.out.registers = self.out.registers.max(self.next);
        first as R
    }

    /// Own memory of so many bytes that is free
    fn beside(&mut self, size: u64) -> Spot {
        let at = self.free;
        self.free = at.saturating_add(size.next_multiple_of(8));
        self.room = self.room.max(self.free);
        Spot::at(Loc::Own { at, block: None })
    }

    fn info(&self, place: PlaceId) -> &'a Rc<Info> {
        let infos = self.infos;
        &infos[self.instance.body()[place].ty.index()]
    }

    /// The register of a number
    fn number(&mut self, word: u64) -> R {
        let to = self.temp(1);
        self.set_number(to, word);
        to
    }

    fn set_number(&mut self, to: R, word: u64) {
        match i32::try_from(word as i64) {
            Ok(small) => self.emit(Op::Small(to, small)),
            Err(_) => {
                self.out.words.push(word);
                let index = self.out.words.len() as u32 - 1;
                self.emit(Op::Word { to, index });
            }
        }
    }

    /// The two registers of a pointer that is known
    fn known_pointer(&mut self, pointer: Pointer) -> R {
        let to = self.temp(2);
        self.set_number(to, pointer.at);
        self.set_number(to + 1, pointer.base.bits());
        to
    }

    /// Puts the value of `words` registers from `from` on in those from `to` on.
    fn move_to(&mut self, to: R, from: R, words: usize) {
        if to == from {
            return;
        }
        // What this statement computed last can go there at once.
        let locals = self.homes.registers + self.homes.blocks.len();
        if (from as usize) >= locals {
            if let [.., Op::Move(first, value), Op::Math { to: own, by, .. }] = &mut self.out.ops[self.start..]
                && (*own == from)
                && (*first == from)
                && (*by != to)
                && (*value != from)
            {
                (*first, *own) = (to, to);
                return;
            }
            if let [.., last] = &mut self.out.ops[self.start..]
                && let Some((own, count)) = last.written()
                && (*own == from)
                && (count == words)
            {
                *own = to;
                return;
            }
        }
        match words {
            1 => self.emit(Op::Move(to, from)),
            2 => self.emit(Op::Move2(to, from)),
            3 => self.emit(Op::Move3(to, from)),
            _ => {}
        }
    }

    // ---------------------------------------------------------------------
    // Statements

    fn stmt(&mut self, stmt: Stmt) -> Lowered<()> {
        match stmt {
            Stmt::Set { to, value } => self.set(to, value),
            Stmt::Call { to, callee, args } => self.call(to, callee, args),
            Stmt::Drop(parts) => {
                let instance = self.instance;
                for &part in &instance.body()[parts] {
                    self.drop_part(part)?;
                }
                Ok(())
            }
            Stmt::Bounds(place) => self.bounds(place),
            Stmt::End(local) => {
                match self.homes.locals[local.index()] {
                    Home::Memory { block: Some(block), .. } => self.emit(Op::End(block)),
                    // Its parts may be written one by one.
                    Home::Memory { block: None, .. } if self.instance.body().locals[local.index()].late => {
                        let info = &self.infos[self.instance.body().locals[local.index()].ty.index()];
                        self.clear(self.home(local), info);
                    }
                    _ => {}
                }
                Ok(())
            }
            // The checkers are done.
            Stmt::Use(_) => Ok(()),
            Stmt::Asm(_) => Err(Why::Assembly.into()),
        }
    }

    /// Checks the last step of `place`.
    fn bounds(&mut self, place: PlaceId) -> Lowered<()> {
        let own = self.instance.body()[place];
        let Some(parent) = own.parent else { return Ok(()) };
        let above = self.place(parent)?;
        let form = &self.info(parent).form;
        let array = match form {
            Form::Array { len, .. } => Some(*len),
            _ => None,
        };
        match own.step {
            Step::Index(index) => {
                let (index, len) = (self.index(index), self.len(above, array)?);
                self.emit(Op::Bounds { index, len });
            }
            Step::FromStart(index) => {
                let (index, len) = (self.number(index.into()), self.len(above, array)?);
                self.emit(Op::Bounds { index, len });
            }
            Step::Range { start, end } => {
                let (start, end) = (self.index(start), self.index(end));
                let len = self.len(above, array)?;
                self.emit(Op::BoundsRange { start, end, len });
                if let Form::Str = form {
                    let text = self.address(above);
                    for at in [start, end] {
                        self.emit(Op::CutAt { text, at });
                    }
                }
            }
            _ => return Ok(()),
        }
        self.checked.push(place);
        Ok(())
    }

    fn exit(&mut self, exit: Exit, own: usize) -> Lowered<()> {
        match exit {
            Exit::Goto(to) => self.goto(to, own),
            Exit::Switch { on, cases, otherwise } => {
                let (got, info) = self.operand(on)?;
                let (on, kind) = self.number_of(got, &info)?;
                let instance = self.instance;
                match instance.body()[cases] {
                    [] => self.goto(otherwise, own),
                    [(case, to)] if (kind == Kind::BOOL) || (case == 0) => {
                        self.jumps.push((self.out.ops.len(), otherwise));
                        self.emit(if case == 0 { Op::If(on, 0) } else { Op::IfNot(on, 0) });
                        self.goto(to, own);
                    }
                    ref cases => {
                        let mut cases: Vec<(u64, u32)> = cases
                            .iter()
                            .map(|&(case, to)| (case as u64, to.index() as u32))
                            .collect();
                        cases.sort_by_key(|&(case, _)| case);
                        let otherwise = otherwise.index() as u32;
                        self.out.switches.push(Switch { cases, otherwise });
                        let index = self.out.switches.len() as u32 - 1;
                        self.emit(Op::Switch { on, index });
                    }
                }
            }
            Exit::Return => {
                let result = &self.infos[self.instance.body().locals[0].ty.index()];
                let words = Class::of(result).words();
                if (words > 0)
                    && let Home::Memory { .. } = self.homes.locals[0]
                {
                    let value = self.load(self.home(LocalId::RESULT), result)?;
                    self.move_to(0, value, words);
                }
                self.emit(Op::Return);
            }
            Exit::Trap(trap) => self.emit(Op::Trap(trap)),
            Exit::Unreachable => return Err(Undefined::Unreachable.into()),
        }
        Ok(())
    }

    /// Goes to `to` from the block `own`, unless that is what comes next.
    fn goto(&mut self, to: BlockId, own: usize) {
        if to.index() != (own + 1) {
            self.jumps.push((self.out.ops.len(), to));
            self.emit(Op::Goto(0));
        }
    }
}

#[cfg(test)]
mod tests {
    use hex_syntax::list::List;

    use super::*;
    use crate::bodies::{tests::file, tree::FnRef};

    /// The instructions of the function `f` of `text`, one on each line
    fn shown(text: &str) -> String {
        let mut p = file(text);
        let app = p.app;
        let errors = p.errors(app);
        assert!(errors.is_empty(), "{}", errors.join("\n"));
        let defs = p.db.package_items(app).defs.clone();
        let def = defs.into_iter().find(|&def| p.db.name_of(def) == "f");
        let of = FnRef {
            def: def.expect("it has an `f`"),
            args: List::EMPTY,
        };
        let made = lower(&mut p.db, Code::Fn(of)).unwrap_or_else(|stop| panic!("{stop:?}"));
        let lines: Vec<String> = made.ops.iter().map(|op| format!("{op:?}")).collect();
        lines.join("\n")
    }

    /// Numbers and pointers stay in registers, and nothing is moved twice.
    #[test]
    fn a_loop_over_a_slice() {
        let text = "fn f(items: &[u32]): u32 {
                        mut total := 0u32;
                        mut i := 0usize;
                        while i < items.len() { total += items[i]; i += 1; }
                        total
                    }
                    pub fn main() {}";
        let expected = "\
Steps(3)
Small(4, 0)
Small(5, 0)
Steps(4)
Move(7, 5)
Move(8, 3)
LessU(6, 7, 8)
IfNot(6, 17)
Steps(5)
Move(9, 5)
Bounds { index: 9, len: 3 }
Index { size: 4, to: 10, pointer: 1, index: 9 }
Load4 { to: 12, pointer: 10, at: 0 }
AddU32(4, 4, 12)
Small(10, 1)
AddU64(5, 5, 10)
Goto(3)
Steps(5)
Move(0, 4)
Return";
        assert_eq!(shown(text), expected);
    }

    /// What a pointer is to has a block in memory, and what is not needs none.
    #[test]
    fn a_struct_in_memory() {
        let text = "struct P { x: i32, y: i8 }
                    fn set(n: &mut i32) { *n = 1; }
                    fn f(a: i32): i32 { mut p := P { x: a, y: 2 }; mut n := 0; set(&mut n); p.x + n + (p.y as i32) }
                    pub fn main() {}";
        let found = shown(text);
        assert_eq!(found.matches("Local {").count(), 1, "{found}");
        assert!(
            found.contains("LoadOwn1S {") && found.contains("LoadOwn4S {"),
            "{found}"
        );
    }
}
