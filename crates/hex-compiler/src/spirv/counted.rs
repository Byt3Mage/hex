//! Which loops end by themselves, whatever the values in them are. After a check that failed, a
//! thread goes on with other values than the program would have. So a loop has to be left at the
//! end of a turn if a check failed in it, unless it is one of these: then the thread leaves after
//! it, which lets a driver make the loop much faster.
//!
//! Such a loop has a variable that comes nearer to an end in each turn, and an end that stays:
//!
//! - `x < end` goes on, `x` is only ever made larger, by a number that is known, from what it was
//!   compared as;
//! - `x == 0` leaves, and `x` is only ever made smaller by 1 in the same way.

use hex_syntax::fx::HashMap;

use super::{
    lower::Lowered,
    module::{Id, op},
    structure::{Exit, Graph, NodeId, Order, Part},
};

struct Facts<'a> {
    lowered: &'a Lowered,
    /// How each value is made: the instruction, and its operands
    made: HashMap<u32, (u32, &'a [u32])>,
    /// Each write of all of a variable: the node, and the value
    writes: HashMap<u32, Vec<(NodeId, u32)>>,
}

/// The first nodes of the loops that end by themselves
pub fn counted(graph: &Graph, order: &Order, lowered: &Lowered) -> Vec<NodeId> {
    if lowered.failed.is_none() {
        return Vec::new();
    }
    let mut facts = Facts {
        lowered,
        made: HashMap::default(),
        writes: HashMap::default(),
    };
    for &node in &order.nodes {
        for part in &graph.nodes[node].parts {
            let Part::Block(block) = part else { continue };
            let Some(made) = &lowered.blocks[*block] else { continue };
            let mut rest = &made.words[..];
            while let Some(&first) = rest.first() {
                let (own, next) = rest.split_at(((first >> 16) as usize).clamp(1, rest.len()));
                match (first & 0xffff, &own[1..]) {
                    (op::STORE, &[to, value, ..]) => facts.writes.entry(to).or_default().push((node, value)),
                    // What is copied may be anything.
                    (op::COPY_MEMORY, &[to, ..]) => facts.writes.entry(to).or_default().push((node, 0)),
                    (op, [_, id, operands @ ..]) => _ = facts.made.insert(*id, (op, operands)),
                    _ => {}
                }
                rest = next;
            }
        }
    }
    let loops = order
        .nodes
        .iter()
        .copied()
        .filter(|&node| matches!(graph.nodes[node].exit, Exit::Loop { .. }));
    loops.filter(|&first| facts.ends(graph, order, first)).collect()
}

impl Facts<'_> {
    fn ends(&self, graph: &Graph, order: &Order, first: NodeId) -> bool {
        let Exit::Loop { back, .. } = graph.nodes[first].exit else { return false };
        let within = graph.within(order, first);
        order.nodes.iter().copied().filter(|&node| within[node]).any(|node| {
            let Exit::If(test, yes, no) = graph.nodes[node].exit else { return false };
            if !order.is_above(node, back) || (within[yes] == within[no]) {
                return false;
            }
            let Some(&(how, &[a, b])) = self.made.get(&test.0) else { return false };
            let (goes_on, ends) = (within[yes], self.lowered.module.known(Id(b)));
            match how {
                op::U_LESS if goes_on => self.stays(b, &within) && self.moves(a, &within, order, back, |by| by > 0),
                // The other way around
                op::U_GREATER if goes_on => self.stays(a, &within) && self.moves(b, &within, order, back, |by| by > 0),
                op::U_GREATER_EQUAL if !goes_on => {
                    self.stays(b, &within) && self.moves(a, &within, order, back, |by| by > 0)
                }
                op::I_EQUAL if !goes_on && (ends == Some(0)) => self.moves(a, &within, order, back, |by| by == -1),
                op::I_NOT_EQUAL if goes_on && (ends == Some(0)) => self.moves(a, &within, order, back, |by| by == -1),
                _ => false,
            }
        })
    }

    /// The variable that `value` was read from. What was written once is what was written to it.
    fn read_from(&self, value: u32) -> Option<u32> {
        let mut value = value;
        for _ in 0..8 {
            let &(op::LOAD, &[from, ..]) = self.made.get(&value)? else { return None };
            match self.writes.get(&from).map(Vec::as_slice) {
                Some(&[(_, only)]) if self.made.get(&only).is_some_and(|&(op, _)| op == op::LOAD) => value = only,
                _ => return Some(from),
            }
        }
        None
    }

    /// Whether `value` is the same in every turn
    fn stays(&self, value: u32, within: &[bool]) -> bool {
        if self.lowered.module.known(Id(value)).is_some() {
            return true;
        }
        let Some(from) = self.read_from(value) else { return false };
        self.writes
            .get(&from)
            .is_none_or(|writes| writes.iter().all(|&(node, _)| !within[node]))
    }

    /// Whether what `value` was read from changes in every turn, and always by a number that is
    /// known and `fits`
    fn moves(&self, value: u32, within: &[bool], order: &Order, back: NodeId, fits: impl Fn(i64) -> bool) -> bool {
        let Some(from) = self.read_from(value) else { return false };
        let Some(writes) = self.writes.get(&from) else { return false };
        let mut always = false;
        for &(node, made) in writes.iter().filter(|&&(node, _)| within[node]) {
            let Some(&(how, &[a, b])) = self.made.get(&made) else { return false };
            let by = self.lowered.module.known(Id(b)).map(|by| i64::from(by as u32 as i32));
            let by = match (how, by) {
                (op::I_ADD, Some(by)) => by,
                (op::I_SUB, Some(by)) => -by,
                _ => return false,
            };
            if !fits(by) || (self.read_from(a) != Some(from)) {
                return false;
            }
            always |= order.is_above(node, back);
        }
        always
    }
}
