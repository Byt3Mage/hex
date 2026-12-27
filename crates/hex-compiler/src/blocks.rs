//! The `comptime` blocks of types (spec 7.5.8), as the one in
//! `struct Ring(N: usize) { items: [u8; N], comptime { if N < 2 { @panic("two slots"); } } }`.
//!
//! Each is a value with the parameters of its type (`made`), so it is checked once, where it
//! is written. It is run once for each set of arguments that the type has a layout for: the
//! first layout of a type puts it among those that wait, and `Db::reach` runs their blocks
//! with all else that the program uses, since it knows where a type is used.

use hex_syntax::{
    fx::{HashMap, HashSet},
    span::Span,
};

use crate::{
    bodies::tree::FnRef,
    db::Db,
    diagnostics::Diagnostic,
    mir::instance::Code,
    source::FileId,
    types::ty::{TyId, TyKind},
};

/// The blocks of one type.
#[derive(Default)]
pub struct Blocks {
    /// Each block for the parameters of the type. One with an error is left out.
    pub values: Vec<FnRef>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Default)]
pub(crate) struct BlocksOf {
    /// Types that have blocks, which were not run for them yet.
    waiting: Vec<TyId>,
    /// Types that were looked through for one that waits.
    seen: HashSet<TyId>,
    /// The first type that each block is run for.
    first: HashMap<FnRef, TyId>,
}

impl Db {
    /// `ty`, which has no parameters, has a layout now. The blocks are not checked here,
    /// since a layout is asked for while other things are.
    pub(crate) fn needs_blocks(&mut self, ty: TyId) {
        if let TyKind::Named { def, .. } = self.types.kind(ty)
            && self.has_blocks(def)
        {
            self.blocks_of.waiting.push(ty);
        }
    }

    /// Takes the types that wait among those that a value of `ty` holds.
    pub(crate) fn waiting_in(&mut self, ty: TyId) -> Vec<TyId> {
        let mut found = Vec::new();
        let mut next = vec![ty];
        while let Some(ty) = next.pop() {
            if !self.any_waits() {
                break;
            }
            let ty = self.types.erase(ty);
            if !self.blocks_of.seen.insert(ty) {
                continue;
            }
            if let Some(at) = self.blocks_of.waiting.iter().position(|&own| own == ty) {
                self.blocks_of.waiting.swap_remove(at);
                found.push(ty);
            }
            next.extend_from_slice(&self.held(ty));
        }
        found
    }

    /// Whether the blocks of `ty` are still to be run.
    pub(crate) fn waits_for_blocks(&mut self, ty: TyId) -> bool {
        self.any_waits() && {
            let ty = self.types.erase(ty);
            self.blocks_of.waiting.contains(&ty)
        }
    }

    pub(crate) fn any_waits(&self) -> bool {
        !self.blocks_of.waiting.is_empty()
    }

    /// Takes every type that waits.
    pub(crate) fn all_waiting(&mut self) -> Vec<TyId> {
        std::mem::take(&mut self.blocks_of.waiting)
    }

    /// What runs for the blocks of `ty`, which is used at `place` if any place tells.
    pub(crate) fn blocks_for(&mut self, ty: TyId, place: Option<(FileId, Span)>) -> Vec<Code> {
        let TyKind::Named { def, args } = self.types.kind(ty) else { return Vec::new() };
        let subst = self.member_subst(def, args);
        let mut codes = Vec::new();
        for value in self.blocks(def).values.iter() {
            let args = self.put_in(&subst, value.args);
            let own = FnRef { args, ..*value };
            self.blocks_of.first.entry(own).or_insert(ty);
            if let Some(place) = place {
                self.use_at(Code::Fn(own), place);
            }
            let of = self.solid(own);
            self.blocks_of.first.entry(of).or_insert(ty);
            codes.push(Code::Fn(of));
        }
        codes
    }

    /// The first type that `of`, a block, is run for. `None` for all else.
    pub(crate) fn block_for(&self, of: FnRef) -> Option<TyId> {
        self.blocks_of.first.get(&of).copied()
    }
}
