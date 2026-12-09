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
    mir::{Body, Local, Operand, Place, Proj, Rvalue, Stmt, Terminator, stmt::Callee},
};

/// The locals a statement reads, and the local it writes whole.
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
    match term {
        Terminator::If { cond, .. } => operand_reads(body, cond, reads),
        Terminator::Switch { value, .. } => operand_reads(body, value, reads),
        Terminator::Return => reads.push(Local::RETURN),
        Terminator::Goto(_) | Terminator::Trap(_) | Terminator::Unreachable => {}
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
    match value {
        Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(_, o, _) | Rvalue::Coerce(_, o, _) => {
            operand_reads(body, o, reads)
        }
        Rvalue::Repeat(o, _) | Rvalue::Variant { payload: o, .. } => operand_reads(body, o, reads),
        Rvalue::Binary(_, a, b) | Rvalue::Overflows(_, a, b) => {
            operand_reads(body, a, reads);
            operand_reads(body, b, reads);
        }
        Rvalue::Aggregate(_, operands) | Rvalue::Intrinsic(_, operands) | Rvalue::Abstract(operands) => {
            operands.iter().for_each(|o| operand_reads(body, o, reads));
        }
        Rvalue::Call(callee, operands) => {
            if let Callee::Value(o) | Callee::Dynamic { object: o, .. } = callee {
                operand_reads(body, o, reads);
            }
            operands.iter().for_each(|o| operand_reads(body, o, reads));
        }
        Rvalue::SubSlice { place, start, end, .. } => {
            place_reads(body, place, reads);
            operand_reads(body, start, reads);
            operand_reads(body, end, reads);
        }
        Rvalue::Ref { place, .. } | Rvalue::IsPresent(place) | Rvalue::VariantIndex(place) | Rvalue::Len(place) => {
            place_reads(body, place, reads)
        }
        Rvalue::Null(_) => {}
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

/// Every place a statement names, read or written.
pub fn stmt_places(stmt: &Stmt) -> Vec<&Place> {
    fn operand<'a>(o: &'a Operand, places: &mut Vec<&'a Place>) {
        if let Some(place) = o.place() {
            places.push(place);
        }
    }
    let mut places = Vec::new();
    match stmt {
        Stmt::Assign(dest, value) => {
            places.push(dest);
            match value {
                Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(_, o, _) | Rvalue::Coerce(_, o, _) => {
                    operand(o, &mut places)
                }
                Rvalue::Repeat(o, _) | Rvalue::Variant { payload: o, .. } => operand(o, &mut places),
                Rvalue::Binary(_, a, b) | Rvalue::Overflows(_, a, b) => {
                    operand(a, &mut places);
                    operand(b, &mut places);
                }
                Rvalue::Aggregate(_, os) | Rvalue::Intrinsic(_, os) | Rvalue::Abstract(os) => {
                    os.iter().for_each(|o| operand(o, &mut places))
                }
                Rvalue::Call(callee, os) => {
                    if let Callee::Value(o) | Callee::Dynamic { object: o, .. } = callee {
                        operand(o, &mut places);
                    }
                    os.iter().for_each(|o| operand(o, &mut places));
                }
                Rvalue::SubSlice { place, start, end, .. } => {
                    places.push(place);
                    operand(start, &mut places);
                    operand(end, &mut places);
                }
                Rvalue::Ref { place, .. }
                | Rvalue::IsPresent(place)
                | Rvalue::VariantIndex(place)
                | Rvalue::Len(place) => places.push(place),
                Rvalue::Null(_) => {}
            }
        }
        Stmt::Check { cond, .. } => operand(cond, &mut places),
    }
    places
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

/// Registers in use over time, for linear scan.
pub struct Registers {
    /// Per register, the intervals it is busy for.
    busy: Vec<Vec<(u32, u32)>>,
}

impl Registers {
    pub fn new(budget: u8) -> Registers {
        Registers { busy: vec![Vec::new(); usize::from(budget)] }
    }

    /// Marks `width` registers from `first` busy over `range`.
    pub fn take(&mut self, first: u8, width: u8, range: (u32, u32)) {
        for reg in first..(first + width) {
            self.busy[usize::from(reg)].push(range);
        }
    }

    /// The lowest run of `width` registers free over `range`, if any.
    pub fn find(&self, width: u8, range: (u32, u32)) -> Option<u8> {
        let budget = self.busy.len();
        let width_regs = usize::from(width);
        (0..=budget.saturating_sub(width_regs))
            .find(|&first| self.free(first as u8, width, range))
            .map(|first| first as u8)
    }

    /// Whether the `width` registers from `first` are free over `range`.
    /// A range whose end is before its start is free wherever nothing is
    /// busy across the gap between them.
    pub fn free(&self, first: u8, width: u8, range: (u32, u32)) -> bool {
        let regs = usize::from(first)..(usize::from(first) + usize::from(width));
        regs.into_iter().all(|reg| {
            self.busy
                .get(reg)
                .is_some_and(|busy| busy.iter().all(|&(lo, hi)| (hi < range.0) || (lo > range.1)))
        })
    }

    /// One past the highest register ever taken.
    pub fn top(&self) -> u8 {
        self.busy
            .iter()
            .rposition(|ranges| !ranges.is_empty())
            .map_or(0, |reg| (reg as u8) + 1)
    }
}
