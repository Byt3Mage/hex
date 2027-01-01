//! Puts the blocks of a body in the order that SPIR-V asks for, and says where paths that part
//! come together again. A GPU runs many threads as one, and this is where those that took one path
//! wait for those that took another.
//!
//! # Rules of SPIR-V
//!
//! A block that chooses between blocks names the one where these meet, its merge block. From inside,
//! only a few blocks can be reached: that merge block, the end of the loop around, where it goes on
//! with its next turn, and the merge block of the switch around. A loop has one block where it
//! begins, one where it goes back, and one where it ends.
//!
//! # How it is done
//!
//! First, each loop is given those three blocks (`Graph::shape_loops`). If it is left to more than
//! one place, the end chooses, by a number in a variable, its route, that is set before leaving.
//!
//! Then the tree of dominators says what is inside of what: a block that is only reached through
//! another is a part of it. One that is reached from several is where they meet (`Writer::node`).
//! For a block with more than one of these, a switch with only one way is put around it, whose
//! merge block is the outer one.
//!
//! What still goes to a place that cannot be reached is sent there in two steps, by way of the
//! merge block in between, which then chooses by the route (`Graph::relay`), and all is written
//! again. That is rare.

use hex_syntax::{
    fx::{HashMap, HashSet},
    index::Idx,
    stack,
};

use super::{
    Stop,
    counted::counted,
    lower::{Lowered, Mark, Way},
    module::{Id, Module, Ty, op, push, storage},
};

/// The number of a node
pub type NodeId = usize;

/// Where paths that meet go on, by a number that each of them sets
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RouteId(u32);

#[derive(Clone, Debug)]
pub struct Node {
    pub parts: Vec<Part>,
    pub exit: Exit,
}

#[derive(Clone, Debug)]
pub enum Part {
    /// What is in this block of the body
    Block(usize),
    /// Sets a route.
    Route(RouteId, u32),
    /// Leaves if a check failed.
    Leave,
    /// Instructions
    Words(Vec<u32>),
}

#[derive(Clone, Debug)]
pub enum Exit {
    To(NodeId),
    If(Id, NodeId, NodeId),
    Switch(Ty, Id, Vec<(u64, NodeId)>, NodeId),
    /// By its route
    Route(RouteId, Vec<(u64, NodeId)>, NodeId),
    Return,
    /// The first block of a loop, with that of its body, the one that goes back, and the end
    Loop {
        body: NodeId,
        back: NodeId,
        end: NodeId,
    },
    /// To the first block of a loop
    Back(NodeId),
}

pub struct Graph {
    pub nodes: Vec<Node>,
    /// How many routes there are
    routes: u32,
}

/// What the nodes are to each other
pub struct Order {
    /// From the first on, each after all that lead to it
    pub nodes: Vec<NodeId>,
    /// Where each is in `nodes`, for one that is reached
    place: Vec<Option<usize>>,
    /// How many others lead to each, not counting those that go back
    before: Vec<u32>,
    /// The last node that every path to it goes through
    above: Vec<Option<NodeId>>,
}

impl Exit {
    /// Where it goes, but not what goes back
    fn next(&self) -> Vec<NodeId> {
        let mut next = match self {
            &Exit::To(to) => vec![to],
            &Exit::If(_, yes, no) => vec![yes, no],
            Exit::Switch(_, _, cases, otherwise) | Exit::Route(_, cases, otherwise) => {
                cases.iter().map(|&(_, to)| to).chain([*otherwise]).collect()
            }
            &Exit::Loop { body, .. } => vec![body],
            Exit::Return | Exit::Back(_) => Vec::new(),
        };
        next.sort_unstable();
        next.dedup();
        next
    }

    /// Whether it is written as a switch. A choice between two is not.
    fn is_switch(&self) -> bool {
        match self {
            Exit::Switch(..) => true,
            Exit::Route(_, cases, _) => cases.len() > 1,
            _ => false,
        }
    }

    fn change(&mut self, from: NodeId, new: NodeId) {
        let change = |to: &mut NodeId| {
            if *to == from {
                *to = new;
            }
        };
        match self {
            Exit::To(to) | Exit::Back(to) => change(to),
            Exit::If(_, yes, no) => [yes, no].into_iter().for_each(change),
            Exit::Switch(_, _, cases, otherwise) | Exit::Route(_, cases, otherwise) => {
                cases.iter_mut().map(|(_, to)| to).chain([otherwise]).for_each(change);
            }
            Exit::Loop { body, .. } => change(body),
            Exit::Return => {}
        }
    }
}

impl Graph {
    fn new(lowered: &Lowered) -> Graph {
        let mut graph = Graph {
            nodes: Vec::with_capacity(lowered.blocks.len()),
            routes: 0,
        };
        for (index, made) in lowered.blocks.iter().enumerate() {
            let exit = match made.as_ref().map(|made| &made.exit) {
                None | Some(Way::Return) => Exit::Return,
                Some(Way::To(to)) => Exit::To(to.index()),
                Some(Way::If(_, yes, no)) if yes == no => Exit::To(yes.index()),
                Some(Way::If(test, yes, no)) => Exit::If(*test, yes.index(), no.index()),
                Some(Way::Switch(ty, value, cases, otherwise)) => {
                    let cases = cases.iter().map(|&(case, to)| (case, to.index())).collect();
                    Exit::Switch(*ty, *value, cases, otherwise.index())
                }
            };
            graph.nodes.push(Node { parts: vec![Part::Block(index)], exit });
        }
        graph
    }

    fn new_route(&mut self) -> RouteId {
        self.routes += 1;
        RouteId(self.routes)
    }

    fn add(&mut self, parts: Vec<Part>, exit: Exit) -> NodeId {
        self.nodes.push(Node { parts, exit });
        self.nodes.len() - 1
    }

    fn order(&self) -> Order {
        let count = self.nodes.len();
        let mut order = Order {
            nodes: Vec::with_capacity(count),
            place: vec![None; count],
            before: vec![0; count],
            above: vec![None; count],
        };
        let mut seen = vec![false; count];
        let mut open = vec![(0, self.nodes[0].exit.next())];
        seen[0] = true;
        while let Some((node, left)) = open.last_mut() {
            match left.pop() {
                Some(to) if !seen[to] => {
                    seen[to] = true;
                    open.push((to, self.nodes[to].exit.next()));
                }
                Some(_) => {}
                None => {
                    order.nodes.push(*node);
                    open.pop();
                }
            }
        }
        order.nodes.reverse();
        for (place, &node) in order.nodes.iter().enumerate() {
            order.place[node] = Some(place);
        }
        // Again and again while loops are not shaped yet, and once when they are
        loop {
            let mut changed = false;
            for &node in &order.nodes {
                for to in self.nodes[node].exit.next() {
                    let above = match order.above[to] {
                        None if to == 0 => continue,
                        None => node,
                        Some(known) => order.meet(known, node),
                    };
                    changed |= order.above[to] != Some(above);
                    order.above[to] = Some(above);
                }
            }
            if !changed {
                break;
            }
        }
        for &node in &order.nodes {
            for to in self.nodes[node].exit.next() {
                order.before[to] += 1;
            }
        }
        order
    }

    /// Puts the parts of a node that one other goes to, and always, at the end of that one. The
    /// three nodes of a loop stay.
    fn join(&mut self) {
        let order = self.order();
        let mut of_loops = HashSet::default();
        for (node, own) in self.nodes.iter().enumerate() {
            if let Exit::Loop { back, end, .. } = own.exit {
                of_loops.extend([node, back, end]);
            }
        }
        for &node in &order.nodes {
            while let Exit::To(to) = self.nodes[node].exit
                && (order.before[to] == 1)
                && (to != 0)
                && (to != node)
                && !of_loops.contains(&to)
            {
                let Node { parts, exit } =
                    std::mem::replace(&mut self.nodes[to], Node { parts: Vec::new(), exit: Exit::Return });
                self.nodes[node].parts.extend(parts);
                self.nodes[node].exit = exit;
            }
        }
    }

    /// Makes what goes from `from` to `to` go to `new`, with a route set if there is one.
    fn turn(&mut self, from: NodeId, to: NodeId, new: NodeId, route: Option<(RouteId, u32)>) {
        // One that was changed already is looked at again.
        if !self.nodes[from].exit.next().contains(&to) {
            return;
        }
        let Some((route, number)) = route else { return self.nodes[from].exit.change(to, new) };
        if let Exit::To(_) = self.nodes[from].exit {
            self.nodes[from].parts.push(Part::Route(route, number));
            self.nodes[from].exit = Exit::To(new);
            return;
        }
        let between = self.add(vec![Part::Route(route, number)], Exit::To(new));
        self.nodes[from].exit.change(to, between);
    }

    /// Which nodes are in the loop that begins with `first`, once it is shaped
    pub fn within(&self, order: &Order, first: NodeId) -> Vec<bool> {
        match self.nodes[first].exit {
            Exit::Loop { back, .. } => self.within_of(order, first, &[back]),
            _ => vec![false; self.nodes.len()],
        }
    }

    /// Which nodes lead from `head` back to it by way of one of `backs`
    fn within_of(&self, order: &Order, head: NodeId, backs: &[NodeId]) -> Vec<bool> {
        let mut leading: Vec<Vec<NodeId>> = vec![Vec::new(); self.nodes.len()];
        for &node in &order.nodes {
            for to in self.nodes[node].exit.next() {
                leading[to].push(node);
            }
            // All of a loop inside is a part of this one.
            if let Exit::Back(first) = self.nodes[node].exit {
                leading[first].push(node);
            }
        }
        let mut within = vec![false; self.nodes.len()];
        within[head] = true;
        let mut open = backs.to_vec();
        while let Some(node) = open.pop() {
            if !std::mem::replace(&mut within[node], true) {
                open.extend(&leading[node]);
            }
        }
        // It is left by its own end, even if that never comes back here.
        for &node in &order.nodes {
            if within[node]
                && (node != head)
                && let Exit::Loop { end, .. } = self.nodes[node].exit
            {
                within[end] = true;
            }
        }
        within
    }

    /// Gives each loop one node where it begins, one where it goes back, and one where it ends.
    fn shape_loops(&mut self) -> Result<(), Stop> {
        // The inner ones first. What is made for one belongs to those around it.
        let order = self.order();
        let is_back = |order: &Order, from: NodeId, to: NodeId| order.is_above(to, from);
        let mut heads: Vec<NodeId> = Vec::new();
        for &node in order.nodes.iter().rev() {
            for to in self.nodes[node].exit.next() {
                match (is_back(&order, node, to), order.place[to] <= order.place[node]) {
                    (true, _) => heads.push(to),
                    (false, true) => {
                        return Err(Stop::Mistake("a loop that is entered in two places".to_string()));
                    }
                    _ => {}
                }
            }
        }
        heads.sort_unstable_by_key(|&head| std::cmp::Reverse(order.place[head]));
        heads.dedup();
        for head in heads {
            let order = self.order();
            let from: Vec<NodeId> = order
                .nodes
                .iter()
                .copied()
                .filter(|&node| self.nodes[node].exit.next().contains(&head))
                .collect();
            let (backs, enters): (Vec<NodeId>, Vec<NodeId>) =
                from.into_iter().partition(|&node| is_back(&order, node, head));
            let within = self.within_of(&order, head, &backs);
            let leaves: Vec<(NodeId, NodeId)> = (order.nodes.iter())
                .filter(|&&node| within[node])
                .flat_map(|&node| self.nodes[node].exit.next().into_iter().map(move |to| (node, to)))
                .filter(|&(_, to)| !within[to])
                .collect();
            let mut targets: Vec<NodeId> = leaves.iter().map(|&(_, to)| to).collect();
            targets.sort_unstable_by_key(|&to| order.place[to]);
            targets.dedup();

            let own = self.new_route();
            let end = match targets[..] {
                [] => self.add(Vec::new(), Exit::Return),
                [to] => self.add(Vec::new(), Exit::To(to)),
                [ref cases @ .., otherwise] => {
                    let cases = cases
                        .iter()
                        .enumerate()
                        .map(|(route, &to)| (route as u64, to))
                        .collect();
                    self.add(Vec::new(), Exit::Route(own, cases, otherwise))
                }
            };
            for (node, to) in leaves {
                let route = targets.iter().position(|&target| target == to).unwrap_or(0) as u32;
                self.turn(node, to, end, (targets.len() > 1).then_some((own, route)));
            }
            let first = self.add(Vec::new(), Exit::Return);
            let back = self.add(Vec::new(), Exit::Back(first));
            let last = self.add(vec![Part::Leave], Exit::To(back));
            self.nodes[first].exit = Exit::Loop { body: head, back, end };
            for node in backs {
                self.turn(node, head, last, None);
            }
            for node in enters {
                self.turn(node, head, first, None);
            }
            if head == 0 {
                // The first node of all has no other before it.
                return Err(Stop::Mistake("a function that begins with a loop".to_string()));
            }
        }
        Ok(())
    }

    /// Makes the switch of `node` a choice between two after another.
    fn unswitch(&mut self, node: NodeId, route: Option<Id>, module: &mut Module) {
        let (ty, value, cases, otherwise) = match std::mem::replace(&mut self.nodes[node].exit, Exit::Return) {
            Exit::Switch(ty, value, cases, otherwise) => (ty, value, cases, otherwise),
            Exit::Route(_, cases, otherwise) => (Ty::U32, module.id(), cases, otherwise),
            exit => return self.nodes[node].exit = exit,
        };
        let (own, flag) = (module.ty(ty), module.ty(Ty::Bool));
        let mut words = Vec::new();
        if let Some(route) = route {
            push(&mut words, op::LOAD, &[own.0, value.0, route.0]);
        }
        let mut next = otherwise;
        for &(case, to) in cases.iter().rev() {
            let (test, case) = (module.id(), module.number(ty, case));
            push(&mut words, op::I_EQUAL, &[flag.0, test.0, value.0, case.0]);
            next = self.add(Vec::new(), Exit::If(test, to, next));
        }
        self.nodes[node].parts.push(Part::Words(words));
        self.nodes[node].exit = Exit::To(next);
    }

    /// Makes what goes from `from` to `to` go by way of the merge block `between`, or of the one
    /// that is before it for others already.
    fn relay(
        &mut self,
        from: NodeId,
        to: NodeId,
        between: NodeId,
        relays: &mut HashMap<NodeId, NodeId>,
        wrapped: &mut HashSet<NodeId>,
    ) {
        // One that was changed for another path already is looked at again.
        if !self.nodes[from].exit.next().contains(&to) {
            return;
        }
        let relay = match relays.get(&between) {
            Some(&relay) if relay != from => relay,
            None if relays.values().any(|&relay| relay == between) => between,
            _ => {
                let route = self.new_route();
                let relay = self.add(Vec::new(), Exit::Route(route, Vec::new(), between));
                for node in 0..relay {
                    if self.nodes[node].exit.next().contains(&between) {
                        self.turn(node, between, relay, Some((route, 0)));
                    }
                }
                if wrapped.contains(&between) {
                    wrapped.insert(relay);
                }
                relays.insert(between, relay);
                relay
            }
        };
        let Exit::Route(route, cases, _) = &mut self.nodes[relay].exit else { return };
        let route = *route;
        let number = match cases.iter().find(|&&(_, known)| known == to) {
            Some(&(number, _)) => number,
            None => {
                let number = cases.len() as u64 + 1;
                cases.push((number, to));
                number
            }
        };
        self.turn(from, to, relay, Some((route, number as u32)));
    }
}

impl Order {
    fn meet(&self, mut a: NodeId, mut b: NodeId) -> NodeId {
        while a != b {
            let (x, y) = (self.place[a], self.place[b]);
            let next = if x > y { &mut a } else { &mut b };
            match self.above[*next] {
                Some(above) => *next = above,
                None => return 0,
            }
        }
        a
    }

    /// Whether every path to `node` goes through `above`, which may be the node itself
    pub fn is_above(&self, above: NodeId, node: NodeId) -> bool {
        let mut node = Some(node);
        while let Some(own) = node {
            if own == above {
                return true;
            }
            node = self.above[own];
        }
        false
    }
}

/// What a node that is being written is inside of
#[derive(Clone, Copy, Debug)]
enum Around {
    Loop {
        back: NodeId,
        end: NodeId,
    },
    /// A choice, and where it ends. Without a merge block, none of its paths comes back, and it is
    /// made by this node.
    Choice {
        merge: Result<NodeId, NodeId>,
        is_switch: bool,
    },
}

/// What is to be changed so that all can be written
#[derive(Default)]
struct Wishes {
    /// A switch goes around what has these merge blocks.
    wrap: Vec<NodeId>,
    /// The first cannot go to the second, but it can to the third.
    relay: Vec<(NodeId, NodeId, NodeId)>,
    /// The switch that these nodes make is to be made by one choice after another.
    unswitch: Vec<NodeId>,
}

struct Writer<'a> {
    graph: &'a Graph,
    order: &'a Order,
    lowered: &'a mut Lowered,
    /// Whether a check may have failed when each node begins
    unsure: &'a [bool],
    /// Merge blocks that a switch has
    wrapped: &'a HashSet<NodeId>,
    /// The nodes that each one is right above
    below: Vec<Vec<NodeId>>,
    /// Those that a loop writes: where it goes back, and where it ends
    of_loops: HashSet<NodeId>,
    labels: Vec<Id>,
    /// The variable of each route
    routes: &'a mut HashMap<RouteId, Id>,
    around: Vec<Around>,
    wishes: Wishes,
    /// The nodes that are written, each of which is once
    written: Vec<bool>,
    out: Vec<u32>,
}

/// The function `id` with the blocks of `lowered`, in the module
pub fn structure(mut lowered: Lowered, id: Id) -> Result<Module, Stop> {
    let mut graph = Graph::new(&lowered);
    graph.join();
    let first = graph.nodes[0].clone();
    graph.nodes.push(first);
    let moved = graph.nodes.len() - 1;
    // Nothing leads to the first node, even if the function begins with a loop.
    graph.nodes[0] = Node { parts: Vec::new(), exit: Exit::To(moved) };
    for node in 1..graph.nodes.len() {
        graph.nodes[node].exit.change(0, moved);
    }
    graph.shape_loops()?;
    let order = graph.order();
    for first in counted(&graph, &order, &lowered) {
        // The node before the one that goes back is only there to leave.
        if let Exit::Loop { back, .. } = graph.nodes[first].exit
            && let Some(last) = order.above[back]
        {
            graph.nodes[last].parts.clear();
        }
    }
    graph.join();

    let mut wrapped = HashSet::default();
    let mut relays = HashMap::default();
    let mut routes = HashMap::default();
    // Each time, something goes one step further out, so this is far more than it takes.
    const MOST: usize = 10_000;
    for _ in 0..MOST {
        let order = graph.order();
        let unsure = unsure(&graph, &order, &lowered);
        let mut below = vec![Vec::new(); graph.nodes.len()];
        let mut of_loops = HashSet::default();
        for &node in &order.nodes {
            if let Some(above) = order.above[node] {
                below[above].push(node);
            }
            if let Exit::Loop { back, end, .. } = graph.nodes[node].exit {
                of_loops.extend([back, end]);
            }
        }
        let labels = graph.nodes.iter().map(|_| lowered.module.id()).collect();
        let mut writer = Writer {
            graph: &graph,
            order: &order,
            lowered: &mut lowered,
            unsure: &unsure,
            wrapped: &wrapped,
            below,
            of_loops,
            labels,
            routes: &mut routes,
            around: Vec::new(),
            wishes: Wishes::default(),
            written: vec![false; graph.nodes.len()],
            out: Vec::new(),
        };
        let label = writer.labels[0];
        push(&mut writer.out, op::BRANCH, &[label.0]);
        writer.node(0)?;
        let Writer { out, wishes, .. } = writer;
        let Wishes { wrap, relay, unswitch } = wishes;
        if wrap.is_empty() && relay.is_empty() && unswitch.is_empty() {
            let Lowered {
                mut module, mut variables, failed, gives_failed, ..
            } = lowered;
            if let Some(failed) = failed {
                // A check has not failed yet.
                let no = module.number(Ty::Bool, 0);
                push(&mut variables, op::STORE, &[failed.0, no.0]);
            }
            module.function(id, gives_failed, &variables, &out);
            return Ok(module);
        }
        // What has to be sent on may be other things once these are there.
        if !wrap.is_empty() {
            wrapped.extend(wrap);
            continue;
        }
        for node in unswitch {
            let route = match graph.nodes[node].exit {
                Exit::Route(route, ..) => Some(variable_of(route, &mut routes, &mut lowered)),
                _ => None,
            };
            graph.unswitch(node, route, &mut lowered.module);
            // It sends no more on.
            relays.retain(|_, relay| *relay != node);
        }
        for (from, to, between) in relay {
            graph.relay(from, to, between, &mut relays, &mut wrapped);
        }
    }
    Err(Stop::Mistake("paths that SPIR-V cannot say".to_string()))
}

/// The variable of `route`, which is there once it is needed
fn variable_of(route: RouteId, routes: &mut HashMap<RouteId, Id>, lowered: &mut Lowered) -> Id {
    if let Some(&known) = routes.get(&route) {
        return known;
    }
    let module = &mut lowered.module;
    let ty = module.ty(Ty::U32);
    let ty = module.pointer(storage::FUNCTION, ty);
    let id = module.id();
    push(&mut lowered.variables, op::VARIABLE, &[ty.0, id.0, storage::FUNCTION]);
    routes.insert(route, id);
    id
}

/// Whether a check may have failed when each node begins, since the thread could last leave
fn unsure(graph: &Graph, order: &Order, lowered: &Lowered) -> Vec<bool> {
    let mut unsure = vec![false; graph.nodes.len()];
    let after = |node: NodeId, mut state: bool| {
        for part in &graph.nodes[node].parts {
            match part {
                Part::Block(block) => {
                    let marks = lowered.blocks[*block].iter().flat_map(|made| &made.marks);
                    marks.for_each(|&(_, mark)| state = mark == Mark::Check);
                }
                Part::Leave => state = false,
                Part::Route(..) | Part::Words(_) => {}
            }
        }
        state
    };
    loop {
        let mut changed = false;
        for &node in &order.nodes {
            if !after(node, unsure[node]) {
                continue;
            }
            let mut next = graph.nodes[node].exit.next();
            if let Exit::Back(first) = graph.nodes[node].exit {
                next.push(first);
            }
            for to in next {
                changed |= !std::mem::replace(&mut unsure[to], true);
            }
        }
        if !changed {
            return unsure;
        }
    }
}

impl Writer<'_> {
    fn put(&mut self, op: u32, words: &[u32]) {
        push(&mut self.out, op, words);
    }

    /// Writes `node` and all that is only reached through it.
    fn node(&mut self, node: NodeId) -> Result<(), Stop> {
        stack::deep(|| {
            let merges: Vec<NodeId> = (self.below[node].iter().copied())
                .filter(|to| (self.order.before[*to] > 1) && !self.of_loops.contains(to))
                .collect();
            let label = self.labels[node];
            self.within(node, label, &merges)
        })
    }

    /// Writes `node`, which begins at `label`, inside what ends at each of `merges`, and these after
    /// it. They are in order, so the last one is the outermost.
    fn within(&mut self, node: NodeId, label: Id, merges: &[NodeId]) -> Result<(), Stop> {
        let Some((&merge, inner)) = merges.split_last() else { return self.own(node, label, None) };
        let is_plain = inner.is_empty() && !self.wrapped.contains(&merge);
        if is_plain {
            let is_switch = self.graph.nodes[node].exit.is_switch();
            self.around.push(Around::Choice { merge: Ok(merge), is_switch });
            self.own(node, label, Some(merge))?;
        } else {
            let start = self.lowered.module.id();
            let zero = self.lowered.module.number(Ty::U32, 0);
            self.put(op::LABEL, &[label.0]);
            self.put(op::SELECTION_MERGE, &[self.labels[merge].0, 0]);
            self.put(op::SWITCH, &[zero.0, start.0]);
            self.around.push(Around::Choice { merge: Ok(merge), is_switch: true });
            self.within(node, start, inner)?;
        }
        self.around.pop();
        self.node(merge)
    }

    /// Writes `node` itself, which ends at `merge` if there is one, and those that it leads to.
    fn own(&mut self, node: NodeId, label: Id, merge: Option<NodeId>) -> Result<(), Stop> {
        let graph = self.graph;
        if std::mem::replace(&mut self.written[node], true) {
            return Err(Stop::Mistake("a block that is a part of two others".to_string()));
        }
        self.put(op::LABEL, &[label.0]);
        let is_unsure = self.parts(node);
        let exit = &graph.nodes[node].exit;
        let is_switch = match exit {
            &Exit::To(to) => {
                self.put(op::BRANCH, &[self.labels[to].0]);
                if self.is_around(to) {
                    self.leads_out(node, to);
                    return Ok(());
                }
                return self.node(to);
            }
            Exit::Return => {
                self.end(is_unsure);
                return Ok(());
            }
            &Exit::Back(first) => {
                self.put(op::BRANCH, &[self.labels[first].0]);
                return Ok(());
            }
            &Exit::Loop { body, back, end } => {
                self.put(op::LOOP_MERGE, &[self.labels[end].0, self.labels[back].0, 0]);
                self.put(op::BRANCH, &[self.labels[body].0]);
                self.around.push(Around::Loop { back, end });
                self.node(body)?;
                self.around.pop();
                match self.order.place[back] {
                    Some(_) => self.node(back)?,
                    None => {
                        self.put(op::LABEL, &[self.labels[back].0]);
                        self.put(op::BRANCH, &[label.0]);
                    }
                }
                return match self.order.place[end] {
                    Some(_) => self.node(end),
                    None => {
                        self.put(op::LABEL, &[self.labels[end].0]);
                        self.put(op::UNREACHABLE, &[]);
                        Ok(())
                    }
                };
            }
            Exit::If(..) | Exit::Switch(..) | Exit::Route(..) => exit.is_switch(),
        };
        let mut inside: Vec<NodeId> = exit.next().into_iter().filter(|&to| !self.is_around(to)).collect();
        inside.sort_unstable_by_key(|&to| self.order.place[to]);
        // Where it ends: where it is said. If its paths do not meet again, the longer one comes after
        // it, as in `if x { return; } ...`. A switch then ends nowhere.
        let after = match (merge, &inside[..]) {
            (None, &[only]) if !is_switch => Some(only),
            (None, &[a, b]) if !is_switch => Some(if self.size(a) <= self.size(b) { b } else { a }),
            _ => None,
        };
        inside.retain(|&to| Some(to) != after);
        let end = match merge.or(after) {
            Some(end) => self.labels[end],
            None => self.lowered.module.id(),
        };
        if merge.is_none() {
            self.around.push(Around::Choice { merge: after.ok_or(node), is_switch });
        }
        // The route, or for a choice between two, whether it is the first
        let route = match exit {
            &Exit::Route(route, ref cases, _) => {
                let (route, ty) = (self.variable_of(route), self.lowered.module.ty(Ty::U32));
                let value = self.lowered.module.id();
                self.put(op::LOAD, &[ty.0, value.0, route.0]);
                match cases[..] {
                    [(case, _)] => {
                        let module = &mut self.lowered.module;
                        let (ty, case, test) = (module.ty(Ty::Bool), module.number(Ty::U32, case), module.id());
                        self.put(op::I_EQUAL, &[ty.0, test.0, value.0, case.0]);
                        test
                    }
                    _ => value,
                }
            }
            _ => Id(0),
        };
        // It goes to its own end, or to a block inside. Only from one of those does a path lead out,
        // so one that does nothing else has a block of its own.
        let mut steps = Vec::new();
        let mut target = |this: &mut Self, to: NodeId| {
            if inside.contains(&to) || (Some(to) == merge.or(after)) {
                return this.labels[to].0;
            }
            this.leads_out(node, to);
            let step = this.lowered.module.id();
            steps.push((step, this.labels[to]));
            step.0
        };
        let (op, words) = match *exit {
            Exit::If(test, yes, no) => (
                op::BRANCH_CONDITIONAL,
                vec![test.0, target(self, yes), target(self, no)],
            ),
            Exit::Route(_, ref cases, otherwise) if !is_switch => {
                let to = cases.first().map_or(otherwise, |&(_, to)| to);
                (
                    op::BRANCH_CONDITIONAL,
                    vec![route.0, target(self, to), target(self, otherwise)],
                )
            }
            Exit::Switch(_, _, ref cases, otherwise) | Exit::Route(_, ref cases, otherwise) => {
                let (ty, value) = match *exit {
                    Exit::Switch(ty, value, ..) => (ty, value),
                    _ => (Ty::U32, route),
                };
                let mut words = vec![value.0, target(self, otherwise)];
                for &(case, to) in cases {
                    words.push(case as u32);
                    if ty == Ty::U64 {
                        words.push((case >> 32) as u32);
                    }
                    words.push(target(self, to));
                }
                (op::SWITCH, words)
            }
            _ => return Err(Stop::Mistake("a choice of its own".to_string())),
        };
        self.put(op::SELECTION_MERGE, &[end.0, 0]);
        self.put(op, &words);
        for (step, to) in steps {
            self.put(op::LABEL, &[step.0]);
            self.put(op::BRANCH, &[to.0]);
        }
        for to in inside {
            self.node(to)?;
        }
        if merge.is_none() {
            self.around.pop();
        }
        match (merge, after) {
            (None, None) => {
                self.put(op::LABEL, &[end.0]);
                self.put(op::UNREACHABLE, &[]);
                Ok(())
            }
            (None, Some(after)) => self.node(after),
            _ => Ok(()),
        }
    }

    /// How many nodes are only reached through `node`, with itself
    fn size(&self, node: NodeId) -> usize {
        let mut size = 0;
        let mut open = vec![node];
        while let Some(node) = open.pop() {
            size += 1;
            open.extend(&self.below[node]);
        }
        size
    }

    /// Whether `to` is where something around ends, or where a loop goes on
    fn is_around(&self, to: NodeId) -> bool {
        for &around in self.around.iter().rev() {
            match around {
                // Nothing but its two ends leads out of a loop.
                Around::Loop { back, end } => return (to == back) || (to == end),
                Around::Choice { merge, .. } if merge == Ok(to) => return true,
                Around::Choice { .. } => {}
            }
        }
        false
    }

    /// Notes what has to change for `from` to go to `to`, which is around it, if anything has.
    fn leads_out(&mut self, from: NodeId, to: NodeId) {
        // The merge block of the switch in between
        let mut switch = None;
        for (depth, &around) in self.around.iter().rev().enumerate() {
            let Around::Choice { merge, is_switch } = around else { return };
            if merge == Ok(to) {
                match switch {
                    _ if (depth == 0) || (is_switch && switch.is_none()) => {}
                    None => self.wishes.wrap.push(to),
                    Some(Ok(between)) => self.wishes.relay.push((from, to, between)),
                    Some(Err(node)) => self.wishes.unswitch.push(node),
                }
                return;
            }
            if is_switch && switch.is_none() {
                switch = Some(merge);
            }
        }
    }

    fn variable_of(&mut self, route: RouteId) -> Id {
        variable_of(route, self.routes, self.lowered)
    }

    /// Writes what is in `node`, and gives whether a check may have failed after it.
    fn parts(&mut self, node: NodeId) -> bool {
        let graph = self.graph;
        let mut unsure = self.unsure[node];
        for part in &graph.nodes[node].parts {
            match *part {
                Part::Block(block) => {
                    let Some(made) = self.lowered.blocks[block].take() else { continue };
                    let mut done = 0;
                    for &(at, mark) in &made.marks {
                        self.out.extend_from_slice(&made.words[done..at]);
                        done = at;
                        if (mark == Mark::Leave) && unsure {
                            self.leave();
                        }
                        unsure = mark == Mark::Check;
                    }
                    self.out.extend_from_slice(&made.words[done..]);
                    self.lowered.blocks[block] = Some(made);
                }
                Part::Route(route, number) => {
                    let variable = self.variable_of(route);
                    let number = self.lowered.module.number(Ty::U32, number.into());
                    self.put(op::STORE, &[variable.0, number.0]);
                }
                Part::Words(ref words) => self.out.extend_from_slice(words),
                Part::Leave => {
                    if unsure {
                        self.leave();
                    }
                    unsure = false;
                }
            }
        }
        unsure
    }

    /// Ends the function. A phase gives whether a check failed, which may be if `is_unsure`.
    fn end(&mut self, is_unsure: bool) {
        if !self.lowered.gives_failed {
            return self.put(op::RETURN, &[]);
        }
        let module = &mut self.lowered.module;
        let given = match self.lowered.failed.filter(|_| is_unsure) {
            Some(failed) => {
                let (ty, value) = (module.ty(Ty::Bool), module.id());
                self.put(op::LOAD, &[ty.0, value.0, failed.0]);
                value
            }
            None => module.number(Ty::Bool, 0),
        };
        self.put(op::RETURN_VALUE, &[given.0]);
    }

    /// Ends the thread if a check failed.
    fn leave(&mut self) {
        let Some(failed) = self.lowered.failed else { return };
        let module = &mut self.lowered.module;
        let ty = module.ty(Ty::Bool);
        let [value, yes, end] = [(); 3].map(|()| module.id());
        self.put(op::LOAD, &[ty.0, value.0, failed.0]);
        self.put(op::SELECTION_MERGE, &[end.0, 0]);
        self.put(op::BRANCH_CONDITIONAL, &[value.0, yes.0, end.0]);
        self.put(op::LABEL, &[yes.0]);
        if self.lowered.gives_failed {
            self.put(op::RETURN_VALUE, &[value.0]);
        } else {
            self.put(op::RETURN, &[]);
        }
        self.put(op::LABEL, &[end.0]);
    }
}
