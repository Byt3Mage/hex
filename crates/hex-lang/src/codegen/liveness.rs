//! Live intervals of the locals held in registers, and the register each
//! one starts in.
//!
//! Every statement and terminator gets a position, block by block in
//! order. A local is live from where it is written to where it is last
//! read, following the control-flow graph: a local live into a block is
//! live from that block's start, and one live out of it until its end.
//! The interval of a local is the span from its first live position to its
//! last, so a loop keeps whatever it reads live throughout.
//!
//! An interval includes both its ends, so the value a statement reads and
//! the one it writes never share registers: writing one part of the result
//! never overwrites a part still to be read.
//!
//! Assignment is linear scan without spilling: locals are taken in order of
//! their first position, each given the lowest run of registers free for
//! its whole interval. A local that does not fit the register budget is
//! left out, and its caller places it on the shadow stack instead.

use crate::{
    bits::Bits,
    mir::{Body, Local, Operand, Place, Proj, Rvalue, Stmt, Terminator},
};

/// How many times each local is read, over the whole body.
pub fn read_counts(body: &Body) -> Vec<u32> {
    let mut counts = vec![0u32; body.locals.len()];
    let mut reads = Vec::new();
    for block in &body.blocks {
        for stmt in &block.stmts {
            stmt_uses(body, stmt, &mut reads);
        }
        term_reads(body, block.terminator(), &mut reads);
    }
    for local in reads {
        counts[local.index()] += 1;
    }
    counts
}

/// The locals a statement reads, and the local it writes whole.
fn stmt_uses(body: &Body, stmt: &Stmt, reads: &mut Vec<Local>) -> Option<Local> {
    match stmt {
        Stmt::Assign(dest, value) => {
            rvalue_reads(body, value, reads);
            match dest.as_local() {
                Some(local) => Some(local),
                None => {
                    // Writing part of a local keeps the rest, so it reads it.
                    place_reads(body, dest, reads);
                    None
                }
            }
        }
        Stmt::Check { cond, .. } => {
            operand_reads(body, cond, reads);
            None
        }
    }
}

/// The locals a terminator reads.
fn term_reads(body: &Body, term: &Terminator, reads: &mut Vec<Local>) {
    if let Some(operand) = term.operand() {
        operand_reads(body, operand, reads);
    }
    if let Terminator::Return = term {
        reads.push(Local::RETURN);
    }
}

/// The locals reading `place` touches: its base and every index.
pub fn place_reads(body: &Body, place: &Place, reads: &mut Vec<Local>) {
    if let crate::mir::Base::Local(local) = place.base {
        reads.push(local);
    }
    for proj in body.projs(*place) {
        if let Proj::Index(index) = proj {
            reads.push(*index);
        }
    }
}

fn operand_reads(body: &Body, operand: &Operand, reads: &mut Vec<Local>) {
    if let Some(place) = operand.place() {
        place_reads(body, place, reads);
    }
}

/// The locals computing `value` reads.
pub fn rvalue_reads(body: &Body, value: &Rvalue, reads: &mut Vec<Local>) {
    value.for_each_operand(|operand| operand_reads(body, operand, reads));
    if let Some(place) = value.named_place() {
        place_reads(body, place, reads);
    }
}

/// Which locals the body borrows, by local index: those some `Ref` or
/// `SubSlice` takes the address of, or of a part of. Code may reach such a
/// local through a reference while writing it.
pub fn borrowed(body: &Body) -> Vec<bool> {
    let mut borrowed = vec![false; body.locals.len()];
    for block in &body.blocks {
        for stmt in &block.stmts {
            if let Stmt::Assign(_, Rvalue::Ref { place, .. } | Rvalue::SubSlice { place, .. }) = stmt
                && let crate::mir::Base::Local(local) = place.base
            {
                borrowed[local.index()] = true;
            }
        }
    }
    borrowed
}

/// Positions of a body: `start[b]` is block `b`'s first, and its
/// terminator is at `start[b] + stmts`.
pub struct Positions {
    pub start: Vec<u32>,
    /// One past the last position.
    pub end: u32,
}

impl Positions {
    pub fn new(body: &Body) -> Positions {
        let mut start = Vec::with_capacity(body.blocks.len());
        let mut next = 0u32;
        for block in &body.blocks {
            start.push(next);
            next += (block.stmts.len() as u32) + 1;
        }
        Positions { start, end: next }
    }
}

/// The interval of each local in `tracked`, or `None` for a local never
/// live. Untracked locals are ignored.
pub fn intervals(body: &Body, positions: &Positions, tracked: &[bool]) -> Vec<Option<(u32, u32)>> {
    let count = body.locals.len();
    let blocks = body.blocks.len();
    // Per block: locals read before being written, and locals written.
    let mut gen_set = vec![Bits::new(count); blocks];
    let mut kill = vec![Bits::new(count); blocks];
    let mut reads = Vec::new();
    for (b, block) in body.blocks.iter().enumerate() {
        reads.clear();
        term_reads(body, block.terminator(), &mut reads);
        for &local in &reads {
            gen_set[b].set(local.index());
        }
        for stmt in block.stmts.iter().rev() {
            reads.clear();
            if let Some(written) = stmt_uses(body, stmt, &mut reads) {
                gen_set[b].clear(written.index());
                kill[b].set(written.index());
            }
            for &local in &reads {
                gen_set[b].set(local.index());
            }
        }
    }
    // Backward data flow to a fixed point: a block's live-out is the union
    // of its successors' live-in, and its live-in is what it reads first
    // plus what passes through it unwritten.
    let mut live_in = vec![Bits::new(count); blocks];
    let mut live_out = vec![Bits::new(count); blocks];
    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..blocks).rev() {
            let mut out = Bits::new(count);
            for s in body.blocks[b].terminator().successors() {
                out.union(&live_in[s.index()]);
            }
            changed |= live_in[b].assign_transfer(&gen_set[b], &out, &kill[b]);
            live_out[b] = out;
        }
    }

    let mut ranges: Vec<Option<(u32, u32)>> = vec![None; count];
    let mut extend = |local: usize, at: u32| {
        if !tracked[local] {
            return;
        }
        ranges[local] = Some(match ranges[local] {
            None => (at, at),
            Some((lo, hi)) => (lo.min(at), hi.max(at)),
        });
    };
    for (b, block) in body.blocks.iter().enumerate() {
        let first = positions.start[b];
        let term = first + (block.stmts.len() as u32);
        for local in live_in[b].iter() {
            extend(local, first);
        }
        for local in live_out[b].iter() {
            extend(local, term);
        }
        for (i, stmt) in block.stmts.iter().enumerate() {
            reads.clear();
            let at = first + (i as u32);
            if let Some(written) = stmt_uses(body, stmt, &mut reads) {
                extend(written.index(), at);
            }
            for &local in &reads {
                extend(local.index(), at);
            }
        }
        reads.clear();
        term_reads(body, block.terminator(), &mut reads);
        for &local in &reads {
            extend(local.index(), term);
        }
    }
    // Arguments arrive at the entry, whatever reads them later.
    for range in ranges.iter_mut().skip(1).take(body.arg_count) {
        if let Some((_, hi)) = *range {
            *range = Some((0, hi));
        }
    }
    ranges
}

/// The VM's registers in use over time, for linear scan: all 256 of them,
/// so any run of registers inside the file can be taken, while each search
/// stays below the limit it is given.
pub struct Registers {
    /// Per register, the intervals it is busy for.
    busy: Vec<Vec<(u32, u32)>>,
}

impl Default for Registers {
    fn default() -> Registers {
        Registers { busy: vec![Vec::new(); Registers::FILE] }
    }
}

impl Registers {
    /// The number of registers a VM function can name.
    pub const FILE: usize = 256;

    /// Marks `width` registers from `first` busy over `range`; registers
    /// past the file are not tracked.
    pub fn take(&mut self, first: u8, width: u8, range: (u32, u32)) {
        let regs = usize::from(first)..(usize::from(first) + usize::from(width));
        for busy in self.busy.iter_mut().take(regs.end).skip(regs.start) {
            busy.push(range);
        }
    }

    /// The lowest run of `width` registers free over `range` that ends at
    /// or below register `limit`, if any.
    pub fn find(&self, width: u8, range: (u32, u32), limit: usize) -> Option<u8> {
        let limit = limit.min(Registers::FILE);
        let last = limit.checked_sub(usize::from(width))?;
        (0..=last)
            .filter_map(|first| u8::try_from(first).ok())
            .find(|&first| self.free(first, width, range))
    }

    /// Whether the `width` registers from `first` are free over `range`.
    /// A range whose end is before its start is free wherever nothing is
    /// busy across the gap between them. A run past the file is not free.
    pub fn free(&self, first: u8, width: u8, range: (u32, u32)) -> bool {
        let regs = usize::from(first)..(usize::from(first) + usize::from(width));
        regs.into_iter().all(|reg| {
            self.busy
                .get(reg)
                .is_some_and(|busy| busy.iter().all(|&(lo, hi)| (hi < range.0) || (lo > range.1)))
        })
    }

    /// One past the highest register ever taken.
    pub fn top(&self) -> usize {
        self.busy
            .iter()
            .rposition(|ranges| !ranges.is_empty())
            .map_or(0, |reg| reg + 1)
    }
}
