//! Writing a body: the block being filled, the span the next statements
//! belong to, and the operations that shape the control flow. Lowering and
//! the compiler's own bodies (`glue`, `compare`, `vtable::dispatch_body`)
//! all write through it, so the small steps every body needs
//! (temporaries, assignments, jumps, constants) are written once.
//!
//! The graph is built only by structured operations (`Structured`), which
//! keep four rules by construction:
//!
//! - every block is finished exactly once;
//! - statements are added only to the open block;
//! - every block a jump can reach is placed, filled and finished;
//! - the body ends with every block finished.
//!
//! A block is made as a `Label`, which only this module can make or place,
//! and which is neither copied nor cloned. Each operation that makes one
//! places it before it returns, so each label is placed exactly once, and
//! a block becomes the open block only when its label is placed. Jumps go
//! to a `Target`, which names a label's block and may be copied freely.
//! The open block is finished when it jumps, branches or ends, or when the
//! next label is placed, which it then falls into. After a jump nothing is
//! open: what follows can never run, and statements added there are
//! dropped.

use super::{
    Trap,
    body::{Block, BlockId, Body, Local, LocalKind},
    operand::{Const, Operand},
    place::{Place, Proj},
    stmt::{Rvalue, Stmt, Terminator},
};
use crate::{
    db::Db,
    sema::ty::{Prim, TyId},
    syntax::span::Span,
};

/// A block jumps may go to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target(BlockId);

impl Target {
    /// The block.
    pub fn block(self) -> BlockId {
        self.0
    }
}

/// A block not placed yet. Only this module makes and places labels, and
/// each operation that makes one places it, so it is placed exactly once.
struct Label(BlockId);

impl Label {
    fn target(&self) -> Target {
        Target(self.0)
    }
}

/// A block while the body is written: its statements, and its terminator
/// once it is finished.
#[derive(Default)]
struct Staged {
    stmts: Vec<Stmt>,
    spans: Vec<Span>,
    term: Option<(Terminator, Span)>,
}

/// A block was left unfinished when the body was done, which the
/// structured operations rule out: the body, its graph replaced by one
/// unreachable block, which must not run.
#[derive(Debug)]
pub struct Unfinished(pub Box<Body>);

pub struct Builder {
    /// The body's locals, arguments and projections; its blocks are written
    /// to `staged` and moved in by `finish`.
    pub body: Body,
    staged: Vec<Staged>,
    /// The block statements are added to, `None` after a jump.
    open: Option<BlockId>,
    /// The blocks in the order they were placed, the entry first: the
    /// order the finished body lists them in, so it reads as the source.
    placed: Vec<BlockId>,
    /// The source span of the statements being added.
    pub span: Span,
}

impl Builder {
    /// A builder for `body`, with its entry block open.
    pub fn new(body: Body) -> Builder {
        Builder {
            body,
            staged: vec![Staged::default()],
            open: Some(BlockId::ENTRY),
            placed: vec![BlockId::ENTRY],
            span: Span::default(),
        }
    }

    /// A new temporary local of type `ty`.
    pub fn temp(&mut self, ty: TyId) -> Place {
        Place::local(self.temp_local(ty))
    }

    /// A new temporary local of type `ty`, as a local.
    pub fn temp_local(&mut self, ty: TyId) -> Local {
        self.body.add_local(ty, LocalKind::Temp, false)
    }

    /// `place` followed by one more projection.
    pub fn project(&mut self, place: Place, proj: Proj) -> Place {
        self.body.project(place, proj)
    }

    /// A new temporary holding `value`.
    pub fn temp_of(&mut self, ty: TyId, value: Rvalue) -> Place {
        let place = self.temp(ty);
        self.assign(place, value);
        place
    }

    /// Whether a block is open: whether code written now can run.
    pub fn is_open(&self) -> bool {
        self.open.is_some()
    }

    /// Adds `stmt` to the open block, or drops it where nothing is open,
    /// after a jump, where it could never run.
    fn push(&mut self, stmt: Stmt) {
        if let Some(open) = self.open {
            let staged = &mut self.staged[open.index()];
            staged.stmts.push(stmt);
            staged.spans.push(self.span);
        }
    }

    pub fn assign(&mut self, place: Place, value: Rvalue) {
        self.push(Stmt::Assign(place, value));
    }

    /// Traps with `trap` unless `cond` is `expected`.
    pub fn check(&mut self, cond: Operand, expected: bool, trap: Trap) {
        self.push(Stmt::Check { cond, expected, trap });
    }

    /// Finishes the open block with `term`, leaving nothing open.
    fn close(&mut self, term: Terminator) {
        if let Some(open) = self.open.take() {
            self.staged[open.index()].term = Some((term, self.span));
        }
    }

    /// Jumps to `target`.
    pub fn jump(&mut self, target: Target) {
        self.close(Terminator::Goto(target.0));
    }

    /// Goes to `then` where `cond` holds and to `otherwise` where it does
    /// not.
    pub fn branch(&mut self, cond: Operand, then: Target, otherwise: Target) {
        self.close(Terminator::If { cond, then: then.0, otherwise: otherwise.0 });
    }

    /// Ends the open block with `term`, which leaves without a jump to a
    /// block of this body: `Return`, `Trap` or `Unreachable`.
    pub fn end(&mut self, term: LeavingTerm) {
        let term = match term {
            LeavingTerm::Return => Terminator::Return,
            LeavingTerm::Trap(trap) => Terminator::Trap(trap),
            LeavingTerm::Unreachable => Terminator::Unreachable,
        };
        self.close(term);
    }

    /// A new label, placed by the operation that made it.
    fn label(&mut self) -> Label {
        self.staged.push(Staged::default());
        Label(BlockId::new(self.staged.len() - 1))
    }

    /// Places `label`: the open block, if any, falls into it, and it
    /// becomes the open block.
    fn place(&mut self, label: Label) {
        self.jump(label.target());
        self.placed.push(label.0);
        self.open = Some(label.0);
    }

    /// A constant of a primitive type.
    pub fn scalar(db: &mut Db, prim: Prim, bits: u64) -> Operand {
        let ty = db.types.prim(prim);
        Operand::Const(Const::Scalar { ty, bits })
    }

    /// An `int` constant.
    pub fn int(db: &mut Db, value: i64) -> Operand {
        Builder::scalar(db, Prim::I64, value as u64)
    }

    pub fn bool(db: &mut Db, value: bool) -> Operand {
        Builder::scalar(db, Prim::Bool, u64::from(value))
    }

    /// A new temporary of type `ty` holding a value only an instance
    /// knows (`Rvalue::Abstract`), read as a copy.
    pub fn abstract_value(&mut self, ty: TyId) -> Operand {
        Operand::Copy(self.temp_of(ty, Rvalue::Abstract(Box::new([]))))
    }

    /// A new `int` local holding `value`, for use in `Proj::Index`.
    pub fn index_local(&mut self, db: &mut Db, value: Operand) -> Local {
        let int = db.types.prim(Prim::I64);
        let local = self.temp_local(int);
        self.assign(Place::local(local), Rvalue::Use(value));
        local
    }

    /// Ends the open block with `last` and returns the body, its blocks in
    /// the order they were placed and its graph simplified (`simplify`).
    /// Every block is finished by then: the entry block is open from the
    /// start, every other block is a label its operation placed once, a
    /// placed block is open until it is finished, and `last` finishes the
    /// one open at the end. `Unfinished` would mean a block escaped that.
    pub fn finish(mut self, last: LeavingTerm) -> Result<Body, Unfinished> {
        self.end(last);
        let mut position = vec![None; self.staged.len()];
        for (at, block) in self.placed.iter().enumerate() {
            position[block.index()] = Some(BlockId::new(at));
        }
        let mut blocks: Vec<Option<Block>> = (0..self.placed.len()).map(|_| None).collect();
        for (index, staged) in self.staged.into_iter().enumerate() {
            let (Some(at), Some((term, term_span))) = (position[index], staged.term) else {
                self.body.blocks = vec![Block::bare(Terminator::Unreachable)];
                return Err(Unfinished(Box::new(self.body)));
            };
            blocks[at.index()] = Some(Block {
                stmts: staged.stmts,
                spans: staged.spans,
                term,
                term_span,
            });
        }
        let mut finished = Vec::with_capacity(blocks.len());
        for block in blocks {
            let Some(mut block) = block else {
                self.body.blocks = vec![Block::bare(Terminator::Unreachable)];
                return Err(Unfinished(Box::new(self.body)));
            };
            let mut escaped = false;
            block.term.retarget(|target| match position[target.index()] {
                Some(at) => at,
                None => {
                    escaped = true;
                    target
                }
            });
            if escaped {
                self.body.blocks = vec![Block::bare(Terminator::Unreachable)];
                return Err(Unfinished(Box::new(self.body)));
            }
            finished.push(block);
        }
        self.body.blocks = finished;
        super::simplify::run(&mut self.body);
        Ok(self.body)
    }
}

/// A terminator that leaves the body or stops it, ending a block without
/// a jump to another block of the body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeavingTerm {
    Return,
    Trap(Trap),
    Unreachable,
}

/// The structured control flow of a body, for whatever writes it: the
/// builder itself, or a writer that holds one, as lowering does, so the
/// code inside each part gets the writer back.
pub trait Structured: Sized {
    fn builder(&mut self) -> &mut Builder;

    /// Runs `part` with a target it may jump to, then places that target
    /// after it: the code `part` leaves open falls into it.
    fn forward<R>(&mut self, part: impl FnOnce(&mut Self, Target) -> R) -> R {
        let label = self.builder().label();
        let target = label.target();
        let result = part(self, target);
        self.builder().place(label);
        result
    }

    /// Places a target, then runs `part`, which may jump back to it, and
    /// then jumps back to it: a loop, left only by a jump out of it.
    fn repeat<R>(&mut self, part: impl FnOnce(&mut Self, Target) -> R) -> R {
        let label = self.builder().label();
        let head = label.target();
        self.builder().place(label);
        let result = part(self, head);
        self.builder().jump(head);
        result
    }

    /// Continues where `cond` is `expected`, and jumps to `fail` where it
    /// is not.
    fn require(&mut self, cond: Operand, expected: bool, fail: Target) {
        let label = self.builder().label();
        let go_on = label.target();
        match expected {
            true => self.builder().branch(cond, go_on, fail),
            false => self.builder().branch(cond, fail, go_on),
        }
        self.builder().place(label);
    }

    /// Each of `items` in turn, as alternatives: `each` is given the item
    /// and a target to jump to when the item does not apply, which tries
    /// the next one; the code it leaves open goes on after the last
    /// alternative. Where none applies, `rest` runs, and the code it leaves
    /// open goes on there too.
    fn alternatives<T>(
        &mut self,
        items: impl IntoIterator<Item = T>,
        mut each: impl FnMut(&mut Self, T, Target),
        rest: impl FnOnce(&mut Self),
    ) {
        self.forward(|this, done| {
            for item in items {
                this.forward(|this, next| {
                    each(this, item, next);
                    this.builder().jump(done);
                });
            }
            rest(this);
        });
    }

    /// `first`, given a target to jump to when it does not apply, which
    /// runs `second` instead; the code either leaves open goes on after
    /// both.
    fn either(&mut self, first: impl FnOnce(&mut Self, Target), second: impl FnOnce(&mut Self)) {
        self.forward(|this, done| {
            this.forward(|this, next| {
                first(this, next);
                this.builder().jump(done);
            });
            second(this);
        });
    }

    /// Switches on `value`: `arm` runs for each of `cases` in turn, given
    /// its position, and for every other value, given `None`. The code
    /// each arm leaves open goes on after the switch.
    fn switch(&mut self, value: Operand, cases: &[u64], mut arm: impl FnMut(&mut Self, Option<usize>)) {
        self.forward(|this, done| {
            let labels: Vec<Label> = cases.iter().map(|_| this.builder().label()).collect();
            let otherwise = this.builder().label();
            let switch = Terminator::Switch {
                value,
                cases: cases
                    .iter()
                    .zip(&labels)
                    .map(|(&bits, label)| (bits, label.0))
                    .collect(),
                otherwise: otherwise.0,
            };
            this.builder().close(switch);
            for (index, label) in labels.into_iter().enumerate() {
                this.builder().place(label);
                arm(this, Some(index));
                this.builder().jump(done);
            }
            this.builder().place(otherwise);
            arm(this, None);
        });
    }
}

impl Structured for Builder {
    fn builder(&mut self) -> &mut Builder {
        self
    }
}
