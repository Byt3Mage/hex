//! Makes a `Body`. Blocks are named before they are filled, so that a branch
//! can go to one that comes later, and are filled one at a time, from `begin`
//! to `exit`.
//!
//! Code that nothing reaches is left out: `begin` opens a block only when an
//! exit already goes to it, and what is added while no block is open is
//! dropped. So whoever lowers `return x; f();` need not look for such code. The
//! block that starts a loop is reached before the exit that goes back to it.

use hex_syntax::{fx::HashMap, index::Idx, list::List, span::Span};

use super::{
    Asm, AsmId, Block, BlockId, Body, CallSlot, Callee, Const, ConstKind, ConstSlot, Exit, Lists, Local, LocalId,
    Owner, Place, PlaceId, Step, Stmt, Tables, TySlot,
};
use crate::types::ty::{ClosureId, TyId};

/// How far each block is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    /// No exit goes to it yet.
    Unreached,
    Reached,
    /// It is open or done.
    Filled,
}

pub struct Builder {
    body: Body,
    places: HashMap<(Option<PlaceId>, Step), PlaceId>,
    tys: HashMap<TyId, TySlot>,
    consts: HashMap<Const, ConstSlot>,
    states: Vec<State>,
    /// The blocks that were opened, in that order.
    order: Vec<BlockId>,
    /// Where the statements of the open block start.
    open: Option<(BlockId, usize)>,
}

impl Builder {
    /// A body with its first block open. Its result and its parameters are the
    /// first locals to add.
    pub fn new(owner: Owner, params: usize) -> Builder {
        let mut builder = Builder {
            body: Body {
                owner,
                locals: Vec::new(),
                params,
                places: Vec::new(),
                blocks: Vec::new(),
                stmts: Vec::new(),
                spans: Vec::new(),
                lists: Lists::default(),
                asms: Vec::new(),
                made: Vec::new(),
                tables: Tables::default(),
            },
            places: HashMap::default(),
            tys: HashMap::default(),
            consts: HashMap::default(),
            states: Vec::new(),
            order: Vec::new(),
            open: None,
        };
        let first = builder.block();
        builder.states[first.index()] = State::Reached;
        builder.begin(first);
        builder
    }

    /// The body as it is so far.
    pub fn body(&self) -> &Body {
        &self.body
    }

    /// The arenas to make the lists of a statement in.
    pub fn lists(&mut self) -> &mut Lists {
        &mut self.body.lists
    }

    // Tables

    pub fn ty(&mut self, ty: TyId) -> TySlot {
        let tys = &mut self.body.tables.tys;
        *self.tys.entry(ty).or_insert_with(|| {
            tys.push(ty);
            TySlot::from_index(tys.len() - 1)
        })
    }

    pub fn constant(&mut self, kind: ConstKind, ty: TyId) -> ConstSlot {
        let consts = &mut self.body.tables.consts;
        let value = Const { kind, ty };
        *self.consts.entry(value).or_insert_with(|| {
            consts.push(value);
            ConstSlot::from_index(consts.len() - 1)
        })
    }

    pub fn callee(&mut self, callee: Callee) -> CallSlot {
        let calls = &mut self.body.tables.calls;
        calls.push(callee);
        CallSlot::from_index(calls.len() - 1)
    }

    // Locals and places

    pub fn local(&mut self, local: Local) -> LocalId {
        self.body.locals.push(local);
        LocalId::from_index(self.body.locals.len() - 1)
    }

    /// A local that the source does not name.
    pub fn temp(&mut self, ty: TyId, span: Span) -> LocalId {
        let ty = self.ty(ty);
        self.local(Local {
            name: None,
            ty,
            declared: None,
            mutable: true,
            late: false,
            span,
        })
    }

    /// The type of the local `place` is written as `written`, with origins.
    pub fn declare(&mut self, place: PlaceId, written: TyId) {
        let written = self.ty(written);
        if let Step::Local(local) = self.body[place].step {
            self.body.locals[local.index()].declared = Some(written);
        }
    }

    /// The place of the whole of a local.
    pub fn local_place(&mut self, local: LocalId) -> PlaceId {
        let ty = self.body[local].ty;
        self.place(None, Step::Local(local), ty)
    }

    /// The part of `parent` at `step`, whose type is `ty`. It has no parent for
    /// a static alone.
    pub fn place(&mut self, parent: Option<PlaceId>, step: Step, ty: TySlot) -> PlaceId {
        let places = &mut self.body.places;
        *self.places.entry((parent, step)).or_insert_with(|| {
            places.push(Place { parent, step, ty });
            PlaceId::from_index(places.len() - 1)
        })
    }

    // Blocks

    /// A new block, to be filled later.
    pub fn block(&mut self) -> BlockId {
        self.states.push(State::Unreached);
        self.body.blocks.push(Block {
            stmts: List::EMPTY,
            exit: Exit::Unreachable,
            span: Span::default(),
        });
        BlockId::from_index(self.body.blocks.len() - 1)
    }

    /// Starts to fill `block`, when an exit goes to it.
    pub fn begin(&mut self, block: BlockId) {
        assert!(self.open.is_none(), "the block before has an exit");
        let state = &mut self.states[block.index()];
        assert!(*state != State::Filled, "a block is filled once");
        if *state == State::Reached {
            *state = State::Filled;
            self.open = Some((block, self.body.stmts.len()));
            self.order.push(block);
        }
    }

    /// Whether what is added now can be reached.
    pub fn is_open(&self) -> bool {
        self.open.is_some()
    }

    pub fn stmt(&mut self, stmt: Stmt, span: Span) {
        if self.open.is_some() {
            self.body.stmts.push(stmt);
            self.body.spans.push(span);
        }
    }

    pub fn asm(&mut self, asm: Asm, span: Span) {
        if self.open.is_some() {
            self.body.asms.push(asm);
            let id = AsmId::from_index(self.body.asms.len() - 1);
            self.stmt(Stmt::Asm(id), span);
        }
    }

    /// The body makes the closure `id`.
    pub fn makes(&mut self, id: ClosureId) {
        if self.open.is_some() {
            self.body.made.push(id);
        }
    }

    /// Ends the open block.
    pub fn exit(&mut self, exit: Exit, span: Span) {
        let Some((block, start)) = self.open.take() else { return };
        for to in exit.targets(&self.body.lists) {
            let state = &mut self.states[to.index()];
            if *state == State::Unreached {
                *state = State::Reached;
            }
        }
        let len = self.body.stmts.len() - start;
        self.body.blocks[block.index()] = Block {
            stmts: List::from_parts((start as u32, len as u32)),
            exit,
            span,
        };
    }

    /// The body, with its blocks in the order they were filled. Those that
    /// nothing reaches are left out, and so are those that only go to another.
    pub fn finish(mut self) -> Body {
        assert!(self.open.is_none(), "the last block has an exit");
        let ends = self.ends();
        self.order.retain(|block| ends[block.index()] == *block);
        let mut ids = ends.clone();
        for (index, old) in self.order.iter().enumerate() {
            ids[old.index()] = BlockId::from_index(index);
        }
        let states = &self.states;
        let renumber = |block: &mut BlockId| {
            assert!(
                states[block.index()] == State::Filled,
                "a block that an exit goes to is filled"
            );
            *block = ids[ends[block.index()].index()];
        };
        let mut blocks: Vec<Block> = self.order.iter().map(|&old| self.body[old]).collect();
        for block in &mut blocks {
            match &mut block.exit {
                Exit::Goto(to) => renumber(to),
                Exit::Switch { on: _, cases, otherwise } => {
                    let cases = self.body.lists.cases.get_mut(*cases);
                    cases.iter_mut().for_each(|(_, to)| renumber(to));
                    renumber(otherwise);
                }
                Exit::Return | Exit::Trap(_) | Exit::Unreachable => {}
            }
        }
        self.body.blocks = blocks;
        self.body
    }

    /// Where going to each block ends up, past those that only go to another.
    fn ends(&self) -> Vec<BlockId> {
        let blocks = &self.body.blocks;
        let next = |block: BlockId| match blocks[block.index()] {
            Block { stmts, exit: Exit::Goto(to), .. } if stmts.is_empty() && (block.index() != 0) => Some(to),
            _ => None,
        };
        let mut ends: Vec<BlockId> = (0..blocks.len()).map(BlockId::from_index).collect();
        // A later block is most often filled later, so its end is known first.
        for &block in self.order.iter().rev() {
            let mut end = block;
            for _ in 0..blocks.len() {
                let Some(to) = next(end) else { break };
                end = if ends[to.index()] == to { to } else { ends[to.index()] };
            }
            // Blocks that go round and round stay as they are.
            if next(end).is_none() {
                ends[block.index()] = end;
            }
        }
        ends
    }
}
