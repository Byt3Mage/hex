//! Bodies: the locals and blocks of one function instance.
//!
//! Locals are numbered in a fixed layout: `_0` is the return place, `_1`
//! to `_n` are the `n` arguments in order, and every later local is a
//! binding or a temporary that lowering added. Block `bb0` is the entry.
//!
//! A block is filled in two steps: statements are pushed one at a time,
//! then `finish` sets its terminator. A block that was never finished is
//! a lowering bug, which `verify` reports.

use super::place::{Base, Place, Proj};
use super::{
    instance::InstanceId,
    stmt::{Stmt, Terminator},
};
use crate::{
    list::List,
    resolve::LocalId,
    sema::{intern::Lists, ty::TyId},
    syntax::span::Span,
};

/// A local of one body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Local(u32);

impl Local {
    /// The local that holds the return value.
    pub const RETURN: Local = Local(0);

    pub const fn new(index: usize) -> Local {
        Local(index as u32)
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A block of one body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(u32);

impl BlockId {
    /// The block execution starts in.
    pub const ENTRY: BlockId = BlockId(0);

    pub const fn new(index: usize) -> BlockId {
        BlockId(index as u32)
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// What a local stands for in the source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalKind {
    Return,
    /// An argument, and the source local it is, when its parameter is a
    /// plain name.
    Arg(Option<LocalId>),
    /// A binding written in the source, as numbered by name resolution.
    User(LocalId),
    /// A value lowering needed, such as an intermediate result.
    Temp,
}

#[derive(Clone, Debug)]
pub struct LocalDecl {
    pub ty: TyId,
    pub kind: LocalKind,
    /// Declared with `var`, so it may be assigned after it is first set.
    pub mutable: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    /// The source span of each statement: `spans[i]` belongs to
    /// `stmts[i]`. Kept apart so passes that only read statements walk a
    /// smaller array.
    pub spans: Vec<Span>,
    /// `None` until the block is finished.
    pub term: Option<Terminator>,
    pub term_span: Span,
}

impl Block {
    /// The terminator of a finished block.
    pub fn terminator(&self) -> &Terminator {
        self.term.as_ref().expect("every block of a lowered body is finished")
    }
}

#[derive(Clone, Debug)]
pub struct Body {
    pub instance: InstanceId,
    pub locals: Vec<LocalDecl>,
    /// How many locals after `_0` are arguments.
    pub arg_count: usize,
    pub blocks: Vec<Block>,
    /// The projection lists of the body's places.
    pub projs: Lists<Proj>,
}

impl Body {
    /// A body with its return place, its arguments, and an empty entry
    /// block.
    pub fn new(instance: InstanceId, params: &[TyId], ret: TyId) -> Body {
        let ret = LocalDecl { ty: ret, kind: LocalKind::Return, mutable: false };
        let args = params
            .iter()
            .map(|&ty| LocalDecl { ty, kind: LocalKind::Arg(None), mutable: false });
        Body {
            instance,
            locals: std::iter::once(ret).chain(args).collect(),
            arg_count: params.len(),
            blocks: vec![Block::default()],
            projs: Lists::default(),
        }
    }

    /// The projections of `place`, from left to right.
    #[inline]
    pub fn projs(&self, place: Place) -> &[Proj] {
        let (start, len) = place.proj.parts();
        self.projs.get(start, len)
    }

    /// `place` followed by one more projection.
    pub fn project(&mut self, place: Place, proj: Proj) -> Place {
        let at = self.projs.begin();
        let (start, len) = place.proj.parts();
        for index in start..(start + len) {
            let prior = self.projs.get(index, 1)[0];
            self.projs.push(prior);
        }
        self.projs.push(proj);
        Place {
            base: place.base,
            proj: List::from_parts(self.projs.finish(at)),
        }
    }

    /// The place starting at `base` and following `projs`.
    pub fn place(&mut self, base: Base, projs: impl IntoIterator<Item = Proj>) -> Place {
        let at = self.projs.begin();
        for proj in projs {
            self.projs.push(proj);
        }
        Place {
            base,
            proj: List::from_parts(self.projs.finish(at)),
        }
    }

    /// Whether some projection of `place` reaches into a union's payload.
    pub fn in_payload(&self, place: Place) -> bool {
        self.projs(place).iter().any(|proj| matches!(proj, Proj::Payload(_)))
    }

    /// The `index`th argument, counting from 0.
    pub fn arg(&self, index: usize) -> Local {
        assert!(index < self.arg_count, "argument {index} of {}", self.arg_count);
        Local::new(index + 1)
    }

    pub fn local(&self, local: Local) -> &LocalDecl {
        &self.locals[local.index()]
    }

    /// Adds a local after every existing one.
    pub fn add_local(&mut self, ty: TyId, kind: LocalKind, mutable: bool) -> Local {
        self.locals.push(LocalDecl { ty, kind, mutable });
        Local::new(self.locals.len() - 1)
    }

    /// Adds an empty, unfinished block.
    pub fn add_block(&mut self) -> BlockId {
        self.blocks.push(Block::default());
        BlockId::new(self.blocks.len() - 1)
    }

    pub fn block(&self, block: BlockId) -> &Block {
        &self.blocks[block.index()]
    }

    /// Appends a statement to an unfinished block.
    pub fn push(&mut self, block: BlockId, stmt: Stmt, span: Span) {
        let block = &mut self.blocks[block.index()];
        assert!(block.term.is_none(), "statements are only added to unfinished blocks");
        block.stmts.push(stmt);
        block.spans.push(span);
    }

    /// Sets the terminator of an unfinished block.
    pub fn finish(&mut self, block: BlockId, term: Terminator, span: Span) {
        let block = &mut self.blocks[block.index()];
        assert!(block.term.is_none(), "a block is finished once");
        block.term = Some(term);
        block.term_span = span;
    }
}
