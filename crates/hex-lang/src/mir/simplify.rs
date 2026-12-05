//! Simplifying a finished body's control-flow graph, without changing
//! what it does: every jump to a block that only jumps on goes straight
//! to where that block goes, a block that is the only way into the block
//! after it takes that block's statements, and blocks execution never
//! reaches are removed, the rest keeping their order. Lowering builds bodies one
//! construct at a time, each with its own join blocks; this leaves the
//! graph as a person would write it.

use super::{
    body::{Block, BlockId, Body},
    stmt::Terminator,
};

/// Simplifies `body`, whose blocks are all finished.
pub fn run(body: &mut Body) {
    thread_jumps(body);
    merge_chains(body);
    remove_unreachable(body);
}

/// Points every jump past the blocks that hold nothing but a `Goto`.
fn thread_jumps(body: &mut Body) {
    let count = body.blocks.len();
    // Where each block's jumps really go: itself, unless it only jumps on.
    let next: Vec<Option<BlockId>> = body
        .blocks
        .iter()
        .map(|block| match (block.stmts.is_empty(), block.terminator()) {
            (true, Terminator::Goto(target)) => Some(*target),
            _ => None,
        })
        .collect();
    let destination = |mut block: BlockId| {
        // A loop of empty blocks never ends; it is followed at most once
        // around, and kept as it is.
        for _ in 0..count {
            match next[block.index()] {
                Some(target) if target != block => block = target,
                _ => break,
            }
        }
        block
    };
    for block in &mut body.blocks {
        if let Some(term) = &mut block.term {
            term.retarget(destination);
        }
    }
}

/// Joins each block that ends in `goto b` with `b`, when it is the only
/// way into `b`: `b`'s statements and terminator move to its end, and `b`
/// is left empty, for `remove_unreachable`. The entry is never joined
/// onto another block.
fn merge_chains(body: &mut Body) {
    let mut entries = vec![0u32; body.blocks.len()];
    entries[BlockId::ENTRY.index()] += 1;
    for block in &body.blocks {
        for target in block.terminator().successors() {
            entries[target.index()] += 1;
        }
    }
    for index in 0..body.blocks.len() {
        while let Terminator::Goto(target) = *body.blocks[index].terminator()
            && (target.index() != index)
            && (entries[target.index()] == 1)
        {
            let next = std::mem::take(&mut body.blocks[target.index()]);
            let block = &mut body.blocks[index];
            block.stmts.extend(next.stmts);
            block.spans.extend(next.spans);
            block.term = next.term;
            block.term_span = next.term_span;
            // The joined block is unreachable now, but still finished.
            body.blocks[target.index()].term = Some(Terminator::Unreachable);
        }
    }
}

/// Removes the blocks the entry never reaches, keeping the others in
/// order with the entry first.
fn remove_unreachable(body: &mut Body) {
    let mut reached = vec![false; body.blocks.len()];
    let mut stack = vec![BlockId::ENTRY];
    while let Some(block) = stack.pop() {
        if std::mem::replace(&mut reached[block.index()], true) {
            continue;
        }
        stack.extend(body.blocks[block.index()].terminator().successors());
    }
    // The new position of each block that stays.
    let mut position = vec![BlockId::ENTRY; body.blocks.len()];
    let mut kept = 0;
    for (index, &is_reached) in reached.iter().enumerate() {
        if is_reached {
            position[index] = BlockId::new(kept);
            kept += 1;
        }
    }
    let blocks: Vec<Block> = std::mem::take(&mut body.blocks)
        .into_iter()
        .zip(&reached)
        .filter_map(|(block, &is_reached)| is_reached.then_some(block))
        .collect();
    body.blocks = blocks;
    for block in &mut body.blocks {
        if let Some(term) = &mut block.term {
            term.retarget(|target| position[target.index()]);
        }
    }
}
