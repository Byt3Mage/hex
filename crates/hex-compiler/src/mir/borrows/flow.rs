//! Where each loan goes.
//!
//! A loan starts in the region of the borrow that made it. At each statement it
//! goes from a region to those that the statement's constraints lead to, and it
//! stays in a region from one point to the next while the region is live: while
//! something that has it in its type may still be used. The points where a loan
//! is in some region are those where it is live.
//!
//! A region behind a `&mut` stands for one set of loans under two names, so a
//! loan that comes into it later was also in it before, where the other name
//! was tied to it. In such a region a loan goes back as well.

use hex_syntax::{fx::HashSet, index::Idx};

use super::regions::{Kind, Region};
use crate::mir::{BlockId, Body};

/// A statement, before it runs, or the exit of a block. The points of a block
/// are next to each other, with its exit last.
pub type Point = u32;

/// What the statements of a body do to its regions.
#[derive(Default)]
pub struct Graph {
    /// The first point of each block, and at last the number of points.
    pub starts: Vec<Point>,
    /// The block of each point.
    pub blocks: Vec<BlockId>,
    /// The points that may come after each exit, by block, and those that may
    /// come before each block.
    pub after: Vec<Vec<Point>>,
    pub before: Vec<Vec<Point>>,
    /// Where the constraints of each point start in `constraints`.
    pub constraint_starts: Vec<u32>,
    /// That each loan in the first region is in the second from there on.
    pub constraints: Vec<(Region, Region)>,
    /// The local that is given a whole new value at each point.
    pub given: Vec<Option<u32>>,
    pub kinds: Vec<Kind>,
    /// Whether loans go back in each region.
    pub is_fixed: Vec<bool>,
    /// The points where each region is live, as sorted ranges without their
    /// ends.
    pub live: Vec<Vec<(Point, Point)>>,
}

/// Where something got to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Node {
    region: Region,
    point: Point,
    /// It is in the region once the statement has run, and not only before.
    is_after: bool,
}

/// A set of points. Emptying it costs nothing, however many it had.
#[derive(Default)]
pub struct Marks {
    /// The turn in which each point was last added.
    turns: Vec<u32>,
    turn: u32,
    any: bool,
}

impl Marks {
    pub fn has(&self, point: Point) -> bool {
        self.turns.get(point as usize).is_some_and(|&turn| turn == self.turn)
    }

    /// Adds `point`, and gives whether it is new.
    fn insert(&mut self, point: Point) -> bool {
        if self.turns.len() <= (point as usize) {
            self.turns.resize((point as usize) + 1, 0);
        }
        self.any = true;
        std::mem::replace(&mut self.turns[point as usize], self.turn) != self.turn
    }

    fn clear(&mut self) {
        self.turn += 1;
        self.any = false;
    }
}

/// What comes of following a loan, or what an origin of the signature holds. One
/// is used for many, so that each allocates nothing.
#[derive(Default)]
pub struct Reach {
    seen: HashSet<Node>,
    left: Vec<Node>,
    /// The points where it may be, before `joined`.
    found: Marks,
    /// The points where it is in a live region.
    pub points: Marks,
    /// The same, with the nearest to where it began first.
    pub order: Vec<Point>,
    /// The outer regions it got to, and those of a function type, each with the
    /// point where it did.
    pub ends: Vec<(Region, Point)>,
}

impl Graph {
    pub fn number(&mut self, body: &Body) {
        let mut next = 0;
        for id in body.block_ids() {
            self.starts.push(next);
            let count = (body[id].stmts.len() + 1) as Point;
            self.blocks.extend((0..count).map(|_| id));
            next += count;
        }
        self.starts.push(next);
        self.before = vec![Vec::new(); body.blocks.len()];
        for id in body.block_ids() {
            let mut after: Vec<Point> = Vec::new();
            for to in body[id].exit.targets(&body.lists) {
                let start = self.starts[to.index()];
                if !after.contains(&start) {
                    after.push(start);
                    let exit = self.exit_of(id);
                    self.before[to.index()].push(exit);
                }
            }
            self.after.push(after);
        }
    }

    pub fn exit_of(&self, block: BlockId) -> Point {
        self.starts[block.index() + 1] - 1
    }

    /// The index of the statement at `point`, or `None` for an exit.
    pub fn stmt(&self, body: &Body, point: Point) -> Option<usize> {
        let block = self.blocks[point as usize];
        let index = (point - self.starts[block.index()]) as usize;
        let stmts = body[block].stmts;
        (index < stmts.len()).then(|| stmts.range().start + index)
    }

    fn each_after(&self, point: Point, f: &mut dyn FnMut(Point)) {
        let block = self.blocks[point as usize];
        match point == self.exit_of(block) {
            true => self.after[block.index()].iter().for_each(|&next| f(next)),
            false => f(point + 1),
        }
    }

    fn each_before(&self, point: Point, f: &mut dyn FnMut(Point)) {
        let block = self.blocks[point as usize];
        match point == self.starts[block.index()] {
            true => self.before[block.index()].iter().for_each(|&before| f(before)),
            false => f(point - 1),
        }
    }

    pub fn is_live(&self, region: Region, point: Point) -> bool {
        match self.kinds[region as usize] {
            Kind::Outer(_) => true,
            Kind::Temp | Kind::Any => false,
            Kind::Local(_) => {
                let ranges = &self.live[region as usize];
                let next = ranges.partition_point(|&(start, _)| start <= point);
                next.checked_sub(1).is_some_and(|index| point < ranges[index].1)
            }
        }
    }

    /// Leaves the points after `from` that can be reached from it by those where
    /// the loan may be, up to where `is_over` says. Going back finds other names
    /// for a region, and not a loan that was there before.
    fn join(&self, reach: &mut Reach, from: Point, is_over: &dyn Fn(Point) -> bool) {
        self.each_after(from, &mut |next| reach.order.push(next));
        let mut index = 0;
        while let Some(&point) = reach.order.get(index) {
            if !reach.found.has(point) || !reach.points.insert(point) {
                reach.order.remove(index);
                continue;
            }
            index += 1;
            if !is_over(point) {
                self.each_after(point, &mut |next| reach.order.push(next));
            }
        }
    }

    pub fn constraints_at(&self, point: Point) -> &[(Region, Region)] {
        let start = self.constraint_starts[point as usize] as usize;
        let end = self.constraint_starts[(point as usize) + 1] as usize;
        &self.constraints[start..end]
    }

    /// Whether the region is of a local that gets a new value at `point`, so
    /// that what it held before is gone.
    fn is_given(&self, region: Region, point: Point) -> bool {
        match (self.kinds[region as usize], self.given[point as usize]) {
            (Kind::Local(local), Some(given)) => local.index() == (given as usize),
            _ => false,
        }
    }

    /// Follows what is in a region once the statement of each point beside it
    /// in `from` has run. A loan (`is_loan`) goes on through outer regions, up to
    /// where `is_over` says that its place is another one. What an outer region
    /// itself holds ends at the next one, which is asked about on its own.
    pub fn follow(&self, reach: &mut Reach, from: &[(Region, Point)], is_loan: bool, is_over: &dyn Fn(Point) -> bool) {
        reach.clear();
        let Reach { seen, left, found, ends, .. } = reach;
        left.extend(
            from.iter()
                .map(|&(region, point)| Node { region, point, is_after: true }),
        );
        while let Some(node) = left.pop() {
            if !seen.insert(node) {
                continue;
            }
            let Node { region, point, is_after } = node;
            let is_end = matches!(self.kinds[region as usize], Kind::Outer(_) | Kind::Any);
            let is_start = from.first().is_some_and(|&(own, _)| own == region);
            if is_end && is_after && !is_start && !ends.iter().any(|&(end, _)| end == region) {
                ends.push((region, point));
            }
            if is_end && !is_loan && !is_start {
                continue;
            }
            for &(a, b) in self.constraints_at(point) {
                if a == region {
                    left.push(Node { region: b, point, is_after: true });
                }
            }
            if !is_after {
                found.insert(point);
                if self.is_fixed[region as usize] {
                    self.each_before(point, &mut |point| left.push(Node { region, point, is_after: true }));
                }
            }
            // What an outer region holds, it holds at every point of `from`.
            let stays = match is_loan {
                true => !is_over(point),
                false => !is_start,
            };
            if stays && (is_after || !self.is_given(region, point)) {
                self.each_after(point, &mut |point| {
                    if self.is_live(region, point) {
                        left.push(Node { region, point, is_after: false });
                    }
                });
            }
            // It was there before the statement too, unless the statement made it.
            if is_after
                && self.is_fixed[region as usize]
                && !self.is_given(region, point)
                && self.is_live(region, point)
                && !matches!(self.kinds[region as usize], Kind::Outer(_))
            {
                left.push(Node { region, point, is_after: false });
            }
        }
        if is_loan {
            self.join(reach, from[0].1, is_over);
        }
    }
}

impl Reach {
    /// Whether it is somewhere after the statements where it began.
    pub fn is_kept(&self) -> bool {
        self.found.any
    }

    fn clear(&mut self) {
        // A set stays as large as its largest use, and clearing goes over all of
        // it.
        if self.seen.capacity() > 4096 {
            self.seen = HashSet::default();
        }
        self.seen.clear();
        self.left.clear();
        self.found.clear();
        self.points.clear();
        self.order.clear();
        self.ends.clear();
    }
}

/// What a statement does to regions, for each point.
#[derive(Default)]
pub struct Events {
    pub all: Vec<Event>,
    /// Where those of each point start, and at last where they end.
    pub starts: Vec<u32>,
}

impl Events {
    fn at(&self, point: Point) -> &[Event] {
        let start = self.starts[point as usize] as usize;
        &self.all[start..(self.starts[(point as usize) + 1] as usize)]
    }
}

/// Which regions are live where, by a set of bits for each block.
pub struct Liveness {
    /// The first region of a local; those before it are outer.
    pub first: usize,
    pub count: usize,
}

/// What a statement does to a region: uses it, or gives its local a new value.
#[derive(Clone, Copy, Debug)]
pub enum Event {
    Use(Region),
    Give(u32),
}

impl Liveness {
    /// Finds the ranges of `graph.live`. `events` gives what happens at a point,
    /// and `of_local` the regions of each local.
    pub fn find(&self, graph: &mut Graph, events: &Events, of_local: &[(Region, Region)]) {
        let blocks = graph.starts.len() - 1;
        let width = self.count.div_ceil(64);
        let mut at_start = vec![0u64; blocks * width];
        let mut is_waiting = vec![true; blocks];
        let mut now = vec![0u64; width];
        let bit = |region: usize| (region / 64, 1u64 << (region % 64));
        let step = |now: &mut [u64], events: &[Event]| {
            for event in events {
                if let Event::Give(local) = *event {
                    let (start, end) = of_local[local as usize];
                    for region in start..end {
                        let (word, bit) = bit(region as usize - self.first);
                        now[word] &= !bit;
                    }
                }
            }
            for event in events {
                if let Event::Use(region) = *event {
                    let (word, bit) = bit(region as usize - self.first);
                    now[word] |= bit;
                }
            }
        };
        let at_end = |graph: &Graph, at_start: &[u64], block: usize, now: &mut Vec<u64>| {
            now.fill(0);
            for &after in &graph.after[block] {
                let next = graph.blocks[after as usize].index();
                for (word, own) in now.iter_mut().enumerate() {
                    *own |= at_start[(next * width) + word];
                }
            }
        };
        while is_waiting.contains(&true) {
            for block in (0..blocks).rev() {
                if !std::mem::take(&mut is_waiting[block]) {
                    continue;
                }
                at_end(graph, &at_start, block, &mut now);
                for point in (graph.starts[block]..graph.starts[block + 1]).rev() {
                    step(&mut now, events.at(point));
                }
                let own = &mut at_start[(block * width)..((block + 1) * width)];
                if own != &now[..] {
                    own.copy_from_slice(&now);
                    for &before in &graph.before[block] {
                        is_waiting[graph.blocks[before as usize].index()] = true;
                    }
                }
            }
        }
        graph.live = vec![Vec::new(); graph.kinds.len()];
        // Going back through each block, a region that is live starts a range at
        // its end and ends it where it was given or first used.
        let mut until: Vec<Point> = vec![0; self.count];
        for block in 0..blocks {
            at_end(graph, &at_start, block, &mut now);
            let end = graph.starts[block + 1];
            for (region, until) in until.iter_mut().enumerate() {
                let (word, bit) = bit(region);
                *until = if (now[word] & bit) != 0 { end } else { 0 };
            }
            let mut found: Vec<(usize, Point, Point)> = Vec::new();
            for point in (graph.starts[block]..end).rev() {
                for event in events.at(point) {
                    if let Event::Give(local) = *event {
                        for region in of_local[local as usize].0..of_local[local as usize].1 {
                            let index = region as usize - self.first;
                            if until[index] > (point + 1) {
                                found.push((index, point + 1, until[index]));
                            }
                            until[index] = 0;
                        }
                    }
                }
                for event in events.at(point) {
                    if let Event::Use(region) = *event {
                        let index = region as usize - self.first;
                        until[index] = until[index].max(point + 1);
                    }
                }
            }
            for (index, &until) in until.iter().enumerate() {
                if until > 0 {
                    found.push((index, graph.starts[block], until));
                }
            }
            found.sort_unstable();
            for (index, start, end) in found {
                graph.live[self.first + index].push((start, end));
            }
        }
    }
}
