//! A cursor for writing a body: the block being filled and the span the
//! next statements belong to. Lowering and the compiler's own glue bodies
//! (`glue`) both write through it, so the small steps every body needs
//! (temporaries, assignments, jumps, constants) are written once.
//!
//! The cursor always points at an unfinished block. Finishing a block with
//! a terminator moves the cursor to a fresh block, which stays unreachable
//! unless something jumps to it; code after a `return`, for example, lands
//! there and is never run.

use super::{
    body::{BlockId, Body, Local, LocalKind},
    operand::{Const, Operand},
    place::Place,
    stmt::{Rvalue, Stmt, Terminator},
    tables::traps::Trap,
};
use crate::{
    db::Db,
    sema::ty::{Prim, TyId},
    syntax::span::Span,
};

pub struct Builder {
    pub body: Body,
    /// The block statements are added to.
    pub block: BlockId,
    /// The source span of the statements being added.
    pub span: Span,
}

impl Builder {
    pub fn new(body: Body) -> Builder {
        Builder { body, block: BlockId::ENTRY, span: Span::default() }
    }

    /// A new temporary local of type `ty`.
    pub fn temp(&mut self, ty: TyId) -> Place {
        Place::local(self.body.add_local(ty, LocalKind::Temp, false))
    }

    /// A new temporary holding `value`.
    pub fn temp_of(&mut self, ty: TyId, value: Rvalue) -> Place {
        let place = self.temp(ty);
        self.assign(place.clone(), value);
        place
    }

    pub fn assign(&mut self, place: Place, value: Rvalue) {
        self.body.push(self.block, Stmt::Assign(place, value), self.span);
    }

    /// Traps with `trap` unless `cond` is `expected`.
    pub fn check(&mut self, cond: Operand, expected: bool, trap: Trap) {
        self.body
            .push(self.block, Stmt::Check { cond, expected, trap }, self.span);
    }

    /// Finishes the current block with `term` and moves to a new block,
    /// reachable only if something jumps to it.
    pub fn terminate(&mut self, term: Terminator) {
        self.body.finish(self.block, term, self.span);
        self.block = self.body.add_block();
    }

    /// Jumps to `target` and continues there.
    pub fn goto(&mut self, target: BlockId) {
        self.body.finish(self.block, Terminator::Goto(target), self.span);
        self.block = target;
    }

    /// Branches on `cond` and continues in a new block where it is true;
    /// returns that block and the block taken where it is false.
    pub fn branch(&mut self, cond: Operand) -> (BlockId, BlockId) {
        let (then, otherwise) = (self.body.add_block(), self.body.add_block());
        self.body
            .finish(self.block, Terminator::If { cond, then, otherwise }, self.span);
        self.block = then;
        (then, otherwise)
    }

    /// Continues in `target`, which must still be unfinished, without
    /// jumping from the current block.
    pub fn switch_to(&mut self, target: BlockId) {
        self.block = target;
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

    /// A new `int` local holding `value`, for use in `Proj::Index`.
    pub fn index_local(&mut self, db: &mut Db, value: Operand) -> Local {
        let int = db.types.prim(Prim::I64);
        let place = self.temp_of(int, Rvalue::Use(value));
        place.as_local().expect("a temporary is a bare local")
    }

    /// Finishes every block still open with `Unreachable` and returns the
    /// body. Open blocks are the fresh ones `terminate` left behind, which
    /// nothing jumps to; empty ones at the end are dropped.
    pub fn finish(mut self) -> Body {
        while self.body.blocks.len() > 1 {
            let last = BlockId::new(self.body.blocks.len() - 1);
            let block = &self.body.blocks[last.index()];
            let targeted = self
                .body
                .blocks
                .iter()
                .filter_map(|b| b.term.as_ref())
                .any(|t| t.successors().contains(&last));
            if block.term.is_some() || !block.stmts.is_empty() || targeted {
                break;
            }
            self.body.blocks.pop();
        }
        for index in 0..self.body.blocks.len() {
            if self.body.blocks[index].term.is_none() {
                let block = BlockId::new(index);
                self.body.finish(block, Terminator::Unreachable, self.span);
            }
        }
        self.body
    }
}
