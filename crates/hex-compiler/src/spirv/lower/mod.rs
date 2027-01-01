//! Writes the blocks of an entry point as SPIR-V, each on its own. `structure` puts them in order.
//!
//! # Values
//!
//! Each number in a local has a variable (`shape`), and every value that goes from one block to
//! another does so through one. So what an instruction makes is only used in its block, and
//! blocks may be put anywhere. Drivers begin by taking such variables apart.
//!
//! # Pointers
//!
//! What a pointer leads to is known as this runs, and is kept beside the leaf that it is in
//! (`Root`). One to memory of the GPU is an address. One into a variable is the index of an
//! element, and the variable is known. All of a body is written again until nothing new is found
//! of its pointers, and then the last one is right: a body is written two or three times.
//!
//! # Checks
//!
//! A check that fails ends the thread (spec 14.9.23). Leaving at each one makes a loop much
//! slower. So a check only remembers that it failed (`Mark::Check`), and the thread leaves
//! before the next thing that others can see (`Mark::Leave`). Until then it goes on with values
//! that do no harm: an index is cut to the last element, a divisor of 0 is 1, and so on. `structure`
//! writes a `Mark::Leave` only where a check may have failed since the last one.
//!
//! What is `unsafe` may rely on a check that failed before it in its function. So the thread
//! leaves before that, too. Checks of its callers do not matter: a safe function does no harm with
//! any value, and an unsafe one is called after such a mark.
//!
//! - `mod`: blocks, statements, and what is known of locals.
//! - `places`: where a place is, and checks of indexes.
//! - `memory`: reads, writes, and copies.
//! - `numbers`: arithmetic, comparisons, and `as`.
//! - `intrinsics`: what `core` leaves to the compiler.
//! - `lanes`: vectors, one lane after the other.

mod intrinsics;
mod lanes;
mod memory;
mod numbers;
mod places;

use std::rc::Rc;

use hex_syntax::{
    fx::{HashMap, HashSet},
    index::Idx,
    span::Span,
    symbol::Symbol,
};

use super::{
    Checks, Stop,
    inline::{Act, CallId, Whole},
    module::{Id, Module, Ty, op, push, storage},
    report::{self, How, Report},
    shape::{Int, Kind, Leaf, Shape, shape},
};
use crate::{
    db::Db,
    eval::{DataId, info::Bits},
    mir::{BlockId, Exit, LocalId, Operand, PlaceId, Step, Stmt, Trap, Value},
    types::ty::{TyId, TyKind},
};

/// A body whose blocks are written
pub struct Lowered {
    pub module: Module,
    pub blocks: Vec<Option<Made>>,
    /// The variables of the function
    pub variables: Vec<u32>,
    /// Those outside it that it uses
    pub interface: Vec<Id>,
    /// The `bool` that says whether a check failed. `None` when there is no check.
    pub failed: Option<Id>,
    /// The function gives whether a check failed, and is no entry point.
    pub gives_failed: bool,
    /// It writes memory of the GPU.
    pub writes: bool,
}

/// A block that is written, without its label and its last instruction
#[derive(Clone, Debug)]
pub struct Made {
    pub words: Vec<u32>,
    /// Where in `words` something is said, in order
    pub marks: Vec<(usize, Mark)>,
    pub exit: Way,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mark {
    /// A check may have failed here.
    Check,
    /// The thread leaves here if one did.
    Leave,
}

/// How a block goes on
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Way {
    To(BlockId),
    If(Id, BlockId, BlockId),
    /// By a number of the type, with a block for each of these, and one for all others
    Switch(Ty, Id, Vec<(u64, BlockId)>, BlockId),
    Return,
}

/// A variable, or data that is known, in `Lower::objects`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ObjectId(u32);

/// Which one an object is, for as long as the body is written again
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Which {
    Local(LocalId),
    /// Needed for a moment. The number is that of the ones that the body has so far.
    Temporary(u32),
    /// All constants of the type that something refers to, in one array: so which one a
    /// reference leads to may be decided as the shader runs.
    Constants,
    /// By its name and its storage class
    Outside(Symbol, u32),
}

/// Values of one type, one after another: usually one
struct Object {
    shape: Rc<Shape>,
    count: u32,
    storage: u32,
    /// Its numbers are the lanes of one vector.
    is_vector: bool,
    /// What the pointer in each leaf leads to
    roots: Vec<Root>,
    /// The bits of all numbers of each leaf, for constants
    values: Option<Vec<Vec<u64>>>,
    /// Every number in it is 0 as it begins. Only memory of a group may be so.
    is_zero: bool,
    /// The variable for each leaf, once it is used
    variables: Vec<Option<Id>>,
    decorations: Rc<[(u32, Vec<u32>)]>,
    /// Each number in it is written once, so one that is known then is known later.
    is_fixed: bool,
}

/// What a constant is in, among those of its type
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Constant {
    Data(DataId),
    /// With a zero after it, or without
    Text(Symbol, bool),
}

/// What a pointer leads to
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Root {
    /// Not known yet, or nothing: it is never read.
    Nothing,
    /// Memory of the GPU. The pointer is an address, of 64 bits.
    Memory,
    /// What the CPU gives. The pointer counts bytes from its start.
    Given,
    /// An object, from this leaf on. The pointer counts values of the type that it is to.
    Object(ObjectId, u32),
}

#[derive(Clone, Copy, Debug)]
struct Pointer {
    root: Root,
    at: Id,
    /// For a slice or a `str`
    len: Option<Id>,
}

/// Where a value is
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Spot {
    /// Behind a pointer that leads nowhere, or without a leaf
    Nowhere,
    /// The value number `at` of its type, counted from the first one in the object
    Object {
        id: ObjectId,
        leaf: u32,
        at: Id,
    },
    Memory {
        base: Id,
        offset: u64,
    },
    Given {
        base: Option<Id>,
        offset: u64,
    },
    /// Bits that are taken as another type, in `Lower::bits`
    Bits {
        index: usize,
        offset: u64,
    },
    /// A field of a packed struct that is in memory, in `Lower::packed`
    Packed(usize),
}

/// A field of a packed struct in memory
#[derive(Clone, Copy, Debug)]
struct Field {
    /// Where the struct is, an integer of this type
    whole: Spot,
    int: Int,
    bits: Bits,
}

/// A place, and how many elements it has if it is a slice or a `str`
#[derive(Clone, Copy, Debug)]
struct Found {
    spot: Spot,
    len: Option<Id>,
}

/// What is known of a body from having written it before
#[derive(Default)]
struct Facts {
    /// The calls in which something is checked
    checked: HashSet<CallId>,
    /// Something new was found.
    changed: bool,
}

struct Lower<'a> {
    db: &'a mut Db,
    whole: &'a Whole,
    checks: Checks,
    /// Another phase comes after this one, and must not when a check failed.
    is_followed: bool,
    facts: Facts,
    shapes: HashMap<TyId, Rc<Shape>>,
    objects: Vec<Object>,
    ids: HashMap<(Which, TyId), ObjectId>,
    /// The name and the type that the code calls each variable outside the functions by
    outside_of: HashMap<ObjectId, (Symbol, TyId)>,
    /// Where each constant begins among those of its type
    starts: HashMap<(Constant, TyId), u32>,
    /// Whether each local is written once, and all of it, so that a number in it may be known
    fixed: Vec<bool>,

    // What follows is made anew each time.
    module: Module,
    variables: Vec<u32>,
    interface: Vec<Id>,
    failed: Option<Id>,
    /// The thread may leave without a mark (`leave_if`).
    leaves: bool,
    writes: bool,
    /// The bits of the leaves of locals that hold a known number
    constants: HashMap<(ObjectId, u32), u64>,
    /// The value that is in each number of a variable now, by the variable and its index in it.
    /// These, and those of memory, are only known until the block ends.
    held: HashMap<(Id, u64), Id>,
    /// The numbers that were read or written last in memory of the GPU: the base, how many bytes
    /// after it, the type, and the value
    remembered: Vec<(Id, u64, Ty, Id)>,
    /// The numbers that are still to be written there. They wait until something may see them, so
    /// that a GPU reads all that it needs first, and then writes at once.
    waiting: Vec<(Id, u64, Ty, Id)>,
    /// No check may have failed since the thread could last leave, in this block.
    is_sure: bool,
    /// The objects that are written while blocks are written once more (`straight_on`)
    copied: Option<Vec<ObjectId>>,
    /// The variables with the index, or the two, that a place was checked for
    indexes: HashMap<PlaceId, [Option<Id>; 2]>,
    /// The numbers whose order each of these values says
    orders: HashMap<Id, (Id, Id, Int)>,
    temporaries: u32,
    bits: Vec<Vec<Id>>,
    packed: Vec<Field>,
    words: Vec<u32>,
    marks: Vec<(usize, Mark)>,
    /// Nothing is checked now, and the thread left already if it had to.
    is_quiet: bool,
    /// How the next access of memory is done, beside what is always said
    access: u32,
    /// The statement that is being written
    call: CallId,
    span: Span,
}

type Lowering<T> = Result<T, Stop>;

/// Writes the blocks of `whole`, in `module`, with these checks. `@panic` is no check.
/// `is_followed` says that it is a phase that another comes after.
pub fn lower(db: &mut Db, whole: &Whole, checks: Checks, is_followed: bool, module: Module) -> Result<Lowered, Stop> {
    let order = order(whole);
    let fixed = fixed(db, whole);
    let mut lower = Lower {
        db,
        whole,
        checks,
        is_followed,
        facts: Facts::default(),
        shapes: HashMap::default(),
        objects: Vec::new(),
        ids: HashMap::default(),
        outside_of: HashMap::default(),
        starts: HashMap::default(),
        fixed,
        module: module.clone(),
        variables: Vec::new(),
        interface: Vec::new(),
        failed: None,
        leaves: false,
        writes: false,
        constants: HashMap::default(),
        held: HashMap::default(),
        remembered: Vec::new(),
        waiting: Vec::new(),
        is_sure: false,
        copied: None,
        indexes: HashMap::default(),
        orders: HashMap::default(),
        temporaries: 0,
        bits: Vec::new(),
        packed: Vec::new(),
        words: Vec::new(),
        marks: Vec::new(),
        is_quiet: false,
        access: 0,
        call: whole.chain.first(),
        span: Span::default(),
    };
    loop {
        let blocks = lower.body(&order)?;
        if !std::mem::take(&mut lower.facts.changed) {
            return Ok(Lowered {
                module: lower.module,
                blocks,
                variables: lower.variables,
                interface: lower.interface,
                failed: lower.failed,
                gives_failed: lower.is_followed && (lower.leaves || lower.failed.is_some()),
                writes: lower.writes,
            });
        }
        lower.start_again(module.clone());
    }
}

/// The blocks from the first on, each after all that lead to it but for the ends of loops
fn order(whole: &Whole) -> Vec<BlockId> {
    let body = &whole.body;
    let mut seen = vec![false; body.blocks.len()];
    let mut order = Vec::with_capacity(body.blocks.len());
    let mut open: Vec<(BlockId, Vec<BlockId>)> = Vec::new();
    let first = BlockId::from_index(0);
    seen[0] = true;
    open.push((first, next(whole, first)));
    while let Some((block, left)) = open.last_mut() {
        match left.pop() {
            Some(to) if !seen[to.index()] => {
                seen[to.index()] = true;
                open.push((to, next(whole, to)));
            }
            Some(_) => {}
            None => {
                order.push(*block);
                open.pop();
            }
        }
    }
    order.reverse();
    order
}

fn next(whole: &Whole, block: BlockId) -> Vec<BlockId> {
    let body = &whole.body;
    match body[block].exit {
        Exit::Goto(to) => vec![to],
        Exit::Switch { cases, otherwise, .. } => {
            let cases = body[cases].iter().map(|&(_, to)| to);
            cases.chain([otherwise]).collect()
        }
        Exit::Return | Exit::Unreachable => Vec::new(),
    }
}

/// Where each block is in `order`
fn place(order: &[BlockId], count: usize) -> Vec<usize> {
    let mut place = vec![0; count];
    order
        .iter()
        .enumerate()
        .for_each(|(index, &id)| place[id.index()] = index);
    place
}

/// Which locals are written once, and never in part or through a pointer
fn fixed(db: &Db, whole: &Whole) -> Vec<bool> {
    let body = &whole.body;
    let mut writes = vec![0_u32; body.locals.len()];
    // The local that a place is in, unless it is behind a pointer, and whether it is all of it.
    let local_of = |mut place: PlaceId| {
        let mut is_whole = true;
        loop {
            match body[place].step {
                Step::Local(local) => return Some((local, is_whole)),
                Step::Deref => return None,
                _ => is_whole = false,
            }
            place = body[place].parent?;
        }
    };
    let is_plain = |ty: TyId| {
        let kind = db.types.kind(db.types.base(ty));
        matches!(
            kind,
            TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Bool | TyKind::Float { .. } | TyKind::Char
        )
    };
    for &stmt in &body.stmts {
        if let Stmt::Set { to, .. } | Stmt::Call { to, .. } = stmt
            && let Some((local, is_whole)) = local_of(to)
        {
            writes[local.index()] += if is_whole { 1 } else { 2 };
        }
        if let Stmt::Set {
            value: Value::Borrow { mutable, place, .. } | Value::Address { mutable, place },
            ..
        } = stmt
            && let Some((local, _)) = local_of(place)
            && (mutable || !is_plain(body.tables[body[local].ty]))
        {
            writes[local.index()] += 2;
        }
    }
    writes.into_iter().map(|count| count == 1).collect()
}

impl Lower<'_> {
    fn start_again(&mut self, module: Module) {
        self.module = module;
        self.variables.clear();
        self.interface.clear();
        self.failed = None;
        self.leaves = false;
        self.writes = false;
        self.constants.clear();
        self.indexes.clear();
        self.orders.clear();
        self.temporaries = 0;
        for object in &mut self.objects {
            object.variables.fill(None);
        }
    }

    /// The error `what` at the statement that is being written
    fn wrong<T>(&mut self, what: impl Into<String>) -> Lowering<T> {
        Err(self.whole.chain.error(self.db, self.call, self.span, what.into()))
    }

    fn mistake<T>(&self, what: &str) -> Lowering<T> {
        Err(Stop::Mistake(what.to_string()))
    }

    // ---------------------------------------------------------------------
    // Blocks

    fn body(&mut self, order: &[BlockId]) -> Lowering<Vec<Option<Made>>> {
        let whole = self.whole;
        let body = &whole.body;
        let place = place(order, body.blocks.len());
        // How many ways lead to each block, of those that were written so far
        let mut ways = vec![0_u32; body.blocks.len()];
        let mut blocks: Vec<Option<Made>> = Vec::new();
        blocks.resize_with(body.blocks.len(), || None);
        let mut is_end_of_loop = vec![false; body.blocks.len()];
        for &id in order {
            for to in next(whole, id) {
                is_end_of_loop[to.index()] |= place[to.index()] <= place[id.index()];
            }
        }
        ways[0] = 1;
        // The block that is being written, under the name of its first one
        let mut open: Option<BlockId> = None;
        for &id in order {
            if ways[id.index()] == 0 {
                continue;
            }
            let goes_on = open.filter(|open| {
                let exit = blocks[open.index()].as_ref().map(|made| &made.exit);
                (exit == Some(&Way::To(id))) && (ways[id.index()] == 1) && !is_end_of_loop[id.index()]
            });
            let own = match goes_on.and_then(|open| Some((open, blocks[open.index()].take()?))) {
                Some((open, Made { words, marks, .. })) => {
                    (self.words, self.marks) = (words, marks);
                    open
                }
                None => {
                    self.close(open, &mut blocks);
                    self.held.clear();
                    self.remembered.clear();
                    self.is_sure = false;
                    id
                }
            };
            self.stmts_of(id)?;
            let mut exit = self.exit(body[id].exit)?;
            while let Way::To(to) = exit
                && let Some(known) = self.straight_on(to, &is_end_of_loop)?
            {
                exit = known;
            }
            let mut reach = |block: BlockId| ways[block.index()] += 1;
            match &exit {
                &Way::To(to) => reach(to),
                &Way::If(_, yes, no) => [yes, no].into_iter().for_each(reach),
                Way::Switch(_, _, cases, otherwise) => {
                    cases.iter().for_each(|&(_, to)| reach(to));
                    reach(*otherwise);
                }
                Way::Return => {}
            }
            blocks[own.index()] = Some(Made {
                words: std::mem::take(&mut self.words),
                marks: std::mem::take(&mut self.marks),
                exit,
            });
            open = Some(own);
        }
        self.close(open, &mut blocks);
        Ok(blocks)
    }

    fn stmts_of(&mut self, id: BlockId) -> Lowering<()> {
        let whole = self.whole;
        let body = &whole.body;
        self.bits.clear();
        self.packed.clear();
        for index in body[id].stmts.range() {
            self.call = whole.calls_of[index];
            self.span = body.spans[index];
            self.stmt(body.stmts[index])?;
        }
        Ok(())
    }

    /// If it is known here where the choice leads that comes after `to`, writes the blocks up to it
    /// once more for this path alone, and gives where it goes on. An optional is made on two paths
    /// that meet before its tag is looked at: this way, neither looks at it.
    fn straight_on(&mut self, to: BlockId, is_end_of_loop: &[bool]) -> Lowering<Option<Way>> {
        const MOST: usize = 24;
        let whole = self.whole;
        let body = &whole.body;
        let mut path = vec![to];
        let mut count = 0;
        loop {
            let last = path[path.len() - 1];
            count += body[last].stmts.len() + 1;
            let is_simple = body[body[last].stmts]
                .iter()
                .all(|stmt| matches!(stmt, Stmt::Set { .. } | Stmt::End(_)));
            if is_end_of_loop[last.index()] || (count > MOST) || !is_simple {
                return Ok(None);
            }
            match body[last].exit {
                Exit::Goto(next) => path.push(next),
                Exit::Switch { .. } => break,
                Exit::Return | Exit::Unreachable => return Ok(None),
            }
        }
        let before = (self.words.len(), self.marks.len(), self.is_sure);
        let known = (
            self.held.clone(),
            self.remembered.clone(),
            self.waiting.clone(),
            self.constants.clone(),
        );
        self.copied = Some(Vec::new());
        for &id in &path {
            self.stmts_of(id)?;
        }
        let exit = self.exit(body[path[path.len() - 1]].exit)?;
        let copied = self.copied.take().unwrap_or_default();
        self.constants = known.3;
        if let Way::To(_) = exit {
            // These are written on more than one path now.
            for id in copied {
                self.facts.changed |= std::mem::replace(&mut self.objects[id.0 as usize].is_fixed, false);
            }
            return Ok(Some(exit));
        }
        self.words.truncate(before.0);
        self.marks.truncate(before.1);
        self.is_sure = before.2;
        (self.held, self.remembered, self.waiting) = (known.0, known.1, known.2);
        Ok(None)
    }

    /// Writes what waits, at the end of the block `open`.
    fn close(&mut self, open: Option<BlockId>, blocks: &mut [Option<Made>]) {
        if let Some(made) = open.and_then(|open| blocks[open.index()].as_mut())
            && !self.waiting.is_empty()
        {
            self.words = std::mem::take(&mut made.words);
            self.write_waiting();
            made.words = std::mem::take(&mut self.words);
        }
    }

    fn exit(&mut self, exit: Exit) -> Lowering<Way> {
        let body = &self.whole.body;
        Ok(match exit {
            Exit::Goto(to) => Way::To(to),
            // What `unsafe` code promises does not happen ends the thread.
            Exit::Return | Exit::Unreachable => Way::Return,
            Exit::Switch { on, cases, otherwise } => {
                let (value, kind) = self.number_of(on)?;
                let ty = self.ty_of(kind);
                let mask = u64::MAX >> (64 - (8 * ty.bytes()));
                let mut cases: Vec<(u64, BlockId)> = body[cases]
                    .iter()
                    .map(|&(case, to)| ((case as u64) & mask, to))
                    .collect();
                let mut otherwise = otherwise;
                if (body[otherwise].exit == Exit::Unreachable)
                    && body[otherwise].stmts.is_empty()
                    && let Some((_, last)) = cases.pop()
                {
                    otherwise = last;
                }
                if let Some(known) = self.module.known(value) {
                    let to = cases
                        .iter()
                        .find(|&&(case, _)| case == known)
                        .map_or(otherwise, |&(_, to)| to);
                    return Ok(Way::To(to));
                }
                match cases[..] {
                    _ if cases.iter().all(|&(_, to)| to == otherwise) => Way::To(otherwise),
                    [(case, to)] => match (ty, case) {
                        (Ty::Bool, 0) => Way::If(value, otherwise, to),
                        (Ty::Bool, _) => Way::If(value, to, otherwise),
                        _ => {
                            let case = self.module.number(ty, case);
                            let is_case = self.make(op::I_EQUAL, Ty::Bool, &[value, case]);
                            Way::If(is_case, to, otherwise)
                        }
                    },
                    [(0, no), (_, yes)] if ty == Ty::Bool => Way::If(value, yes, no),
                    [(_, yes), (_, no)] if ty == Ty::Bool => Way::If(value, yes, no),
                    _ => Way::Switch(ty, value, cases, otherwise),
                }
            }
        })
    }

    fn stmt(&mut self, stmt: Stmt) -> Lowering<()> {
        let whole = self.whole;
        let body = &whole.body;
        match stmt {
            Stmt::Set { to, value } => self.set(to, value),
            Stmt::Call { to, callee, args } => match whole.calls[callee.index()] {
                Act::Intrinsic(intrinsic) => {
                    let of = match body.tables[callee] {
                        crate::mir::Callee::Fn(of) => of,
                        _ => return self.mistake("an intrinsic that is no function"),
                    };
                    self.intrinsic(intrinsic, of, &body[args], to)
                }
                Act::Order => self.order_of(&body[args], to),
                Act::Promise => {
                    self.promised();
                    Ok(())
                }
            },
            Stmt::Bounds(place) => self.bounds(place),
            Stmt::End(_) | Stmt::Use(_) => Ok(()),
            Stmt::Drop(_) | Stmt::Asm(_) => self.mistake("a statement that `inline` replaces"),
        }
    }

    fn set(&mut self, to: PlaceId, value: Value) -> Lowering<()> {
        let whole = self.whole;
        let body = &whole.body;
        let ty = self.place_ty(to);
        let shape = self.shape(ty)?;
        if shape.leaves.is_empty() {
            return Ok(());
        }
        let to = self.place(to)?.spot;
        match value {
            Value::Use(from) => self.put(ty, from, to),
            Value::Borrow { place, .. } | Value::Address { place, .. } => {
                let pointer = self.pointer_to(place)?;
                self.write_pointer(to, pointer)
            }
            Value::Unary(op, a) => match self.lanes_of(a)? {
                Some(lanes) => self.each_lane(lanes, to, |this, [x, _]| this.unary(op, x), a, None),
                None => {
                    let a = self.number_of(a)?;
                    let (made, kind) = self.unary(op, a)?;
                    self.write_number(to, kind, made)
                }
            },
            Value::Binary(crate::mir::BinOp::Concat, a, b) => self.join(ty, a, b, to),
            Value::Binary(op, a, b) => match self.lanes_of(a)? {
                Some(lanes) => self.binary_lanes(lanes, op, a, b, ty, to),
                None => {
                    if let crate::mir::BinOp::Compare(how) = op
                        && let Some(made) = self.compare_pointers(how, a, b)?
                    {
                        return self.write_number(to, Kind::Bool, made);
                    }
                    let (a, b) = (self.number_of(a)?, self.number_of(b)?);
                    let (made, kind) = self.binary(op, a, b)?;
                    self.write_number(to, kind, made)
                }
            },
            Value::Convert(how, from) => self.convert(how, from, ty, to),
            Value::Build(parts) => {
                let made = self.apart(ty, &body[parts], to)?;
                for (index, &part) in body[parts].iter().enumerate() {
                    let own = self.operand_ty(part);
                    let part_at = self.part(&shape, made, index as u32)?;
                    self.put(own, part, part_at)?;
                }
                self.copy(ty, made, to)
            }
            Value::Variant { index, payload } => {
                let made = self.apart(ty, &[payload], to)?;
                self.write_variant(&shape, index, payload, made)?;
                self.copy(ty, made, to)
            }
            Value::Repeat { value, .. } => {
                let own = self.operand_ty(value);
                let count = shape.leaves.first().map_or(0, |leaf| leaf.count);
                let each = self.shape(own)?.leaves.first().map_or(1, |leaf| leaf.count);
                self.repeat(count / each, |this, index| {
                    let to = this.element_of(ty, to, index)?;
                    this.put(own, value, to)
                })
            }
            Value::Tag(place) => {
                let own = self.place_ty(place);
                let from = self.place(place)?.spot;
                let made = self.read_tag(own, from)?;
                let kind = self.kind(ty)?;
                self.write_number(to, kind, made)
            }
            Value::Len(place) => {
                let len = self.len(place)?;
                self.write_number(to, Kind::Int(Int::U32), len)
            }
            Value::TypeOf(_) => self.wrong("a shader has no `any(...)`, whose type is only known as it runs"),
        }
    }

    // ---------------------------------------------------------------------
    // Instructions

    /// Adds an instruction that makes a value of the type `ty`.
    fn make(&mut self, op: u32, ty: Ty, operands: &[Id]) -> Id {
        let ty = self.module.ty(ty);
        self.make_of(op, ty, operands)
    }

    fn make_of(&mut self, op: u32, ty: Id, operands: &[Id]) -> Id {
        let id = self.module.id();
        self.words.push((((operands.len() as u32) + 3) << 16) | op);
        self.words.extend([ty.0, id.0]);
        self.words.extend(operands.iter().map(|operand| operand.0));
        id
    }

    /// Adds an instruction that makes nothing.
    fn act(&mut self, op: u32, operands: &[u32]) {
        push(&mut self.words, op, operands);
    }

    fn u32(&mut self, value: u32) -> Id {
        self.module.number(Ty::U32, value.into())
    }

    /// Begins a new block of SPIR-V in this one.
    fn label(&mut self, id: Id) {
        self.act(op::LABEL, &[id.0]);
    }

    /// Does `then` if `test` holds.
    fn when(&mut self, test: Id, then: impl FnOnce(&mut Self) -> Lowering<()>) -> Lowering<()> {
        match self.module.known(test) {
            Some(0) => return Ok(()),
            Some(_) => return then(self),
            None => {}
        }
        self.write_waiting();
        let end = self.only_if(test);
        let (held, remembered) = (self.held.clone(), self.remembered.clone());
        then(self)?;
        self.write_waiting();
        self.act(op::BRANCH, &[end.0]);
        self.label(end);
        // What is known now is what was known before, and is so either way.
        let after = std::mem::replace(&mut self.held, held);
        self.held.retain(|key, value| after.get(key) == Some(value));
        let after = std::mem::replace(&mut self.remembered, remembered);
        self.remembered.retain(|own| after.contains(own));
        Ok(())
    }

    /// Ends the thread if `test` holds, since this check failed.
    fn leave_if(&mut self, test: Id, trap: Trap) {
        if self.module.known(test) == Some(0) {
            return;
        }
        self.write_waiting();
        let end = self.only_if(test);
        if self.checks == Checks::Report {
            self.report(trap, How::Plain, trap.text().to_string(), Vec::new());
        } else if self.is_followed {
            let failed = self.module.number(Ty::Bool, 1);
            self.act(op::RETURN_VALUE, &[failed.0]);
            self.leaves = true;
        } else {
            self.act(op::RETURN, &[]);
            self.leaves = true;
        }
        self.label(end);
    }

    /// Begins a block for the threads for which `test` holds, and gives the one that comes after.
    fn only_if(&mut self, test: Id) -> Id {
        let (yes, end) = (self.module.id(), self.module.id());
        self.act(op::SELECTION_MERGE, &[end.0, 0]);
        self.act(op::BRANCH_CONDITIONAL, &[test.0, yes.0, end.0]);
        self.label(yes);
        end
    }

    /// Does `each` for every number below `count`: one after another when they are few.
    fn repeat(&mut self, count: u32, mut each: impl FnMut(&mut Self, Id) -> Lowering<()>) -> Lowering<()> {
        const FEW: u32 = 16;
        if count <= FEW {
            for index in 0..count {
                let index = self.u32(index);
                each(self, index)?;
            }
            return Ok(());
        }
        let count = self.u32(count);
        self.repeat_by(count, each)
    }

    fn repeat_by(&mut self, count: Id, mut each: impl FnMut(&mut Self, Id) -> Lowering<()>) -> Lowering<()> {
        let ty = self.module.ty(Ty::U32);
        let counter = self.new_variable(ty);
        let (zero, one) = (self.u32(0), self.u32(1));
        self.act(op::STORE, &[counter.0, zero.0]);
        self.forget();
        let [head, test, body, next, end] = [(); 5].map(|()| self.module.id());
        self.act(op::BRANCH, &[head.0]);
        self.label(head);
        self.act(op::LOOP_MERGE, &[end.0, next.0, 0]);
        self.act(op::BRANCH, &[test.0]);
        self.label(test);
        let index = self.make(op::LOAD, Ty::U32, &[counter]);
        let goes_on = self.make(op::U_LESS, Ty::Bool, &[index, count]);
        self.act(op::BRANCH_CONDITIONAL, &[goes_on.0, body.0, end.0]);
        self.label(body);
        each(self, index)?;
        self.write_waiting();
        self.act(op::BRANCH, &[next.0]);
        self.label(next);
        let after = self.make(op::I_ADD, Ty::U32, &[index, one]);
        self.act(op::STORE, &[counter.0, after.0]);
        self.act(op::BRANCH, &[head.0]);
        self.label(end);
        self.forget();
        Ok(())
    }

    /// Nothing is known of what is in variables and in memory.
    fn forget(&mut self) {
        self.write_waiting();
        self.held.clear();
        self.remembered.clear();
    }

    /// The number in a variable that has one
    fn load(&mut self, variable: Id, ty: Ty) -> Id {
        if let Some(&known) = self.held.get(&(variable, 0)) {
            return known;
        }
        let value = self.make(op::LOAD, ty, &[variable]);
        self.held.insert((variable, 0), value);
        value
    }

    fn store(&mut self, variable: Id, value: Id) {
        self.held.insert((variable, 0), value);
        self.act(op::STORE, &[variable.0, value.0]);
    }

    /// A variable of the function
    fn new_variable(&mut self, ty: Id) -> Id {
        let ty = self.module.pointer(storage::FUNCTION, ty);
        let id = self.module.id();
        push(&mut self.variables, op::VARIABLE, &[ty.0, id.0, storage::FUNCTION]);
        id
    }

    // ---------------------------------------------------------------------
    // Checks

    /// Remembers that the thread is to end if `test` holds, since this check failed. A shader that
    /// reports ends here.
    fn check(&mut self, test: Id, trap: Trap) {
        match self.checks {
            Checks::None => return,
            Checks::Leave if self.module.known(test) == Some(0) => return,
            Checks::Leave => {}
            Checks::Report => return self.leave_if(test, trap),
        }
        let failed = match self.failed {
            Some(known) => known,
            None => {
                let ty = self.module.ty(Ty::Bool);
                let id = self.new_variable(ty);
                *self.failed.insert(id)
            }
        };
        let before = self.load(failed, Ty::Bool);
        let after = self.either(before, test);
        self.store(failed, after);
        self.marks.push((self.words.len(), Mark::Check));
        self.is_sure = false;
        let mut around = Some(self.call);
        while let Some(call) = around {
            if !self.facts.checked.insert(call) {
                break;
            }
            self.facts.changed = true;
            around = self.whole.chain.around(call);
        }
    }

    /// Before what others can see: the thread leaves if a check failed.
    fn leave(&mut self) {
        if (self.checks == Checks::Leave) && !self.is_quiet && !self.is_sure {
            self.write_waiting();
            self.is_sure = true;
            self.marks.push((self.words.len(), Mark::Leave));
            if let Some(failed) = self.failed {
                // The thread is still here.
                let no = self.module.number(Ty::Bool, 0);
                self.held.insert((failed, 0), no);
            }
        }
    }

    /// Ends all work with what this trap says, in a shader that reports. Nothing runs after it.
    fn end_with(&mut self, trap: Trap, how: How, text: String, values: Vec<[Id; 3]>) {
        if self.checks == Checks::Report {
            self.write_waiting();
            // The block still has to end.
            let always = self.module.number(Ty::Bool, 1);
            let end = self.only_if(always);
            self.report(trap, how, text, values);
            self.label(end);
        }
    }

    fn report(&mut self, trap: Trap, how: How, text: String, values: Vec<[Id; 3]>) {
        let (file, line, column) = match self.whole.chain.shown(self.db, self.call, self.span) {
            Some((file, span)) => self.db.line_and_column(file, span),
            None => ("generated".to_string(), 0, 0),
        };
        let report = Report {
            code: trap.code(),
            how,
            text,
            file,
            line,
            column,
            values,
        };
        report::abort(&mut self.module, &mut self.words, &mut self.interface, &report);
    }

    /// Does `act`, which checks nothing, and before which the thread left if it had to.
    fn quietly<T>(&mut self, act: impl FnOnce(&mut Self) -> T) -> T {
        let before = std::mem::replace(&mut self.is_quiet, true);
        let made = act(self);
        self.is_quiet = before;
        made
    }

    /// Before what is `unsafe`, which may rely on a check of its function
    fn promised(&mut self) {
        if self.facts.checked.contains(&self.call) {
            self.leave();
        }
    }

    // ---------------------------------------------------------------------
    // What the body says

    fn shape(&mut self, ty: TyId) -> Lowering<Rc<Shape>> {
        if let Some(known) = self.shapes.get(&ty) {
            return Ok(known.clone());
        }
        match shape(self.db, ty) {
            Ok(found) => {
                let found = Rc::new(found);
                self.shapes.insert(ty, found.clone());
                Ok(found)
            }
            Err(what) => self.wrong(what),
        }
    }

    fn place_ty(&self, place: PlaceId) -> TyId {
        self.whole.body.tables[self.whole.body[place].ty]
    }

    fn operand_ty(&self, operand: Operand) -> TyId {
        let body = &self.whole.body;
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_ty(place),
            Operand::Const(slot) => body.tables[slot].ty,
        }
    }

    /// The kind of the number that a value of the type `ty` is, or of the tag that is all of it
    fn kind(&mut self, ty: TyId) -> Lowering<Kind> {
        let shape = self.shape(ty)?;
        match shape.leaves[..] {
            [Leaf { kind, count: 1 }] => Ok(kind),
            _ => {
                let what = format!("`{}` as a number", self.db.show(ty));
                self.mistake(&what)
            }
        }
    }

    fn ty_of(&self, kind: Kind) -> Ty {
        match kind {
            Kind::Bool => Ty::Bool,
            Kind::Int(int) => int.ty(),
            Kind::Float(ty) => ty,
            Kind::Pointer => Ty::U32,
        }
    }
}
