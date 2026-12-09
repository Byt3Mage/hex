//! Inlining and reference forwarding (spec 12.7): the form of a body the
//! VM back end compiles, which `optimize` then simplifies. The interpreter runs bodies as lowered, so
//! comparing the two also checks this pass.
//!
//! **Inlining.** A call of a known function is replaced by the callee's
//! body when the callee is a *leaf*: after its own calls are inlined, its
//! body has no call and no loop, and at most `LIMIT` statements. Branches
//! are allowed. The callee's locals are added to the caller after its
//! own, and the arguments are assigned to the callee's argument locals.
//!
//! - A callee of one block is spliced in place of the call, followed by a
//!   move of its return local to the call's destination.
//! - A callee of several blocks splits the caller's block at the call:
//!   the statements before it, then the callee's blocks, then a new block
//!   that moves the return local to the destination and runs the rest.
//!   Each `Return` of the callee jumps to that block. The new blocks sit
//!   right after the split one, in that order, so the back end lays the
//!   code out as it reads, and later blocks are renumbered.
//!
//! A leaf has no call, so nothing that reaches a cycle of calls is a leaf,
//! and the answer is the same in any order the bodies are asked for
//! (`Db::inlined_body` treats a body still being inlined as not a leaf).
//!
//! **Forwarding.** A local assigned once, as `&p` where `p` is a local
//! followed by fields, or as a copy of such a local, always holds the
//! address of `p`; `p`'s address never changes. So `(*r).x` reads `p.x`,
//! and every such place is rewritten. A forwarded local nothing reads any
//! more is not assigned at all, so `p` may stay in registers: `v.len()`
//! becomes a read of the field `v.len`.

use std::rc::Rc;

use super::{
    body::{Block, BlockId, Body, Local, LocalDecl, LocalKind},
    instance::{self, InstanceId, Item},
    mono::is_foreign,
    operand::Operand,
    place::{Base, Place, Proj},
    stmt::{Callee, Rvalue, Stmt, Terminator},
    visit,
};
use crate::{db::Db, diagnostics::Diagnostic, syntax::span::Span};

/// The most statements a leaf may have, over all its blocks.
pub const LIMIT: usize = 12;

/// The body of `id` with its calls of leaves inlined, its references
/// forwarded, and the result optimized. Computed by `Db::inlined_body`.
pub fn inlined_body(db: &mut Db, id: InstanceId) -> Body {
    let mut body = match db.checked_body(id) {
        Ok(body) => (*body).clone(),
        // Code generation is asked only for instances that passed their
        // checks (`mono::collect`); one that failed must not run.
        Err(_unchecked) => {
            let at = instance::item_at(db, db.instances.get(id).item);
            let reported = db.internal_error(Diagnostic::internal(
                at,
                "code generation reached a body that failed its checks",
            ));
            return Body::broken(db, id, reported);
        }
    };
    // Blocks a splice adds are visited too: the callee's hold no call,
    // and the block after them holds the rest of the split one.
    let mut index = 0;
    while index < body.blocks.len() {
        let mut at = 0;
        while at < body.blocks[index].stmts.len() {
            let call = match &body.blocks[index].stmts[at] {
                Stmt::Assign(dest, Rvalue::Call(Callee::Fn(callee), args)) => Some((*dest, *callee, args.clone())),
                _ => None,
            };
            let Some((dest, callee, args)) = call else {
                at += 1;
                continue;
            };
            // A call that passes another number of arguments than the
            // callee takes, which the verifier refuses of every body, is
            // kept as it is.
            let Some(leaf) = leaf(db, id, callee).filter(|leaf| leaf.arg_count == args.len()) else {
                at += 1;
                continue;
            };
            // A callee that must not run makes its caller one too.
            let span = body.blocks[index].spans[at];
            if leaf.blocks.len() > 1 {
                // The rest of this block is now the block after the callee's.
                split(&mut body, index, at, &leaf, dest, &args, span);
                break;
            }
            at = splice(&mut body, index, at, &leaf, dest, &args, span);
        }
        index += 1;
    }
    forward(&mut body);
    super::optimize::run(db, &mut body);
    // Inlining, forwarding and optimizing each keep every invariant of MIR;
    // a body that breaks one after them is a compiler bug, and is never
    // compiled.
    match super::verify::check(db, &body) {
        Ok(()) => body,
        Err(unverified) => {
            let problem = match unverified {
                super::verify::Unverified::Malformed(problem) => problem,
                super::verify::Unverified::Erroneous(_) => "a checked body holds an error after inlining".to_string(),
            };
            let at = instance::item_at(db, db.instances.get(id).item);
            let what = "an inlined and optimized body breaks an invariant of MIR";
            let reported = db.internal_error(Diagnostic::internal_detail(at, what, problem));
            Body::broken(db, id, reported)
        }
    }
}

/// The inlined body of `callee` when a call of it from `caller` is
/// inlined: when it is a leaf, has a body, and is compiled into the same
/// module as the caller.
fn leaf(db: &mut Db, caller: InstanceId, callee: InstanceId) -> Option<Rc<Body>> {
    if is_foreign(db, callee) || imported(db, caller, callee) {
        return None;
    }
    let body = db.try_inlined_body(callee)?;
    // A broken body is never compiled, so the call of it is kept.
    if body.broken.is_some() {
        return None;
    }
    let stmts: usize = body.blocks.iter().map(|block| block.stmts.len()).sum();
    let calls = body
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(stmt, Stmt::Assign(_, Rvalue::Call(..))));
    let leaf = (stmts <= LIMIT) && !calls && !loops(&body);
    leaf.then_some(body)
}

/// Whether control can come back to a block of `body` it has left: a
/// depth-first walk from the entry finds an edge to a block still on its
/// path.
fn loops(body: &Body) -> bool {
    // 0: not reached yet; 1: on the current path; 2: finished.
    let mut state = vec![0u8; body.blocks.len()];
    // Each entry is a block and how many of its successors are done.
    let mut path = vec![(BlockId::ENTRY, 0)];
    state[0] = 1;
    while let Some((block, done)) = path.pop() {
        let Some(next) = body.block(block).terminator().successors().nth(done) else {
            state[block.index()] = 2;
            continue;
        };
        path.push((block, done + 1));
        match state[next.index()] {
            0 => {
                state[next.index()] = 1;
                path.push((next, 0));
            }
            1 => return true,
            _ => {}
        }
    }
    false
}

/// Whether a call of `callee` from `caller` may become a VM import: a
/// function of another user package, with no generic arguments (spec
/// 12.2). Glue belongs to no package, so it never inlines such a call.
fn imported(db: &mut Db, caller: InstanceId, callee: InstanceId) -> bool {
    let instance = db.instances.get(callee);
    let Item::Def(def) = instance.item else { return false };
    let package = db.def(def).package;
    if (package == db.core_package()) || !instance.args.is_empty() {
        return false;
    }
    let ours = db.instances.get(caller).owner().map(|owner| db.def(owner).package);
    ours != Some(package)
}

/// Adds the locals of `callee` after the caller's, as temporaries, and
/// gives the first one's index, which the callee's `_0` becomes.
fn add_locals(body: &mut Body, callee: &Body) -> usize {
    let first = body.locals.len();
    for decl in &callee.locals {
        body.locals.push(LocalDecl { kind: LocalKind::Temp, ..*decl });
    }
    first
}

/// The callee's local `of`, among the caller's locals from `first` on.
fn moved(first: usize, of: Local) -> Local {
    Local::new(first + of.index())
}

/// `place`, a place of `callee`, as the same place among the caller's
/// locals from `first` on.
fn rebase(body: &mut Body, callee: &Body, first: usize, place: &mut Place) {
    let base = match place.base {
        Base::Local(of) => Base::Local(moved(first, of)),
        constant => constant,
    };
    let projs = callee.projs(*place).iter().map(|proj| match *proj {
        Proj::Index(of) => Proj::Index(moved(first, of)),
        other => other,
    });
    *place = body.place(base, projs);
}

/// The statements that pass `args` to the callee's argument locals, one
/// each: a call is inlined only when it passes as many as the callee takes
/// (`inlined_body`).
fn pass(callee: &Body, first: usize, args: &[Operand]) -> Vec<Stmt> {
    callee
        .args()
        .zip(args)
        .map(|(to, arg)| Stmt::Assign(Place::local(moved(first, to)), Rvalue::Use(arg.clone())))
        .collect()
}

/// The statements of `block` of the callee, moved among the caller's
/// locals from `first` on.
fn copy_stmts(body: &mut Body, callee: &Body, first: usize, block: &Block) -> Vec<Stmt> {
    block
        .stmts
        .iter()
        .map(|stmt| {
            let mut stmt = stmt.clone();
            visit::stmt(&mut stmt, &mut |place| rebase(body, callee, first, place));
            stmt
        })
        .collect()
}

/// `dest = move _0`, the callee's `_0` among the caller's locals.
fn result(first: usize, dest: Place) -> Stmt {
    let ret = Operand::Move(Place::local(moved(first, Local::RETURN)));
    Stmt::Assign(dest, Rvalue::Use(ret))
}

/// Replaces the call `dest = callee(args)`, statement `at` of block
/// `index`, with the statements of `callee`, a leaf of one block. Gives
/// the index of the first statement after them.
fn splice(body: &mut Body, index: usize, at: usize, callee: &Body, dest: Place, args: &[Operand], span: Span) -> usize {
    let first = add_locals(body, callee);
    let mut stmts = pass(callee, first, args);
    stmts.extend(copy_stmts(body, callee, first, &callee.blocks[0]));
    stmts.push(result(first, dest));
    let count = stmts.len();
    let block = &mut body.blocks[index];
    block.stmts.splice(at..=at, stmts);
    block.spans.splice(at..=at, std::iter::repeat_n(span, count));
    at + count
}

/// Replaces the call `dest = callee(args)`, statement `at` of block
/// `index`, with the blocks of `callee`, a leaf of several, as the module
/// docs describe.
fn split(body: &mut Body, index: usize, at: usize, callee: &Body, dest: Place, args: &[Operand], span: Span) {
    let first = add_locals(body, callee);
    // The callee's blocks go at `index + 1` on, and the rest of this block
    // after them, so every later block moves up by that many.
    let added = callee.blocks.len() + 1;
    let shift = |target: BlockId| match target.index() > index {
        true => BlockId::new(target.index() + added),
        false => target,
    };
    for block in &mut body.blocks {
        block.term.retarget(shift);
    }
    let entry = BlockId::new(index + 1);
    let after = BlockId::new(index + added);

    // The split block: the statements before the call, then the
    // arguments, then a jump to the callee's entry.
    let block = &mut body.blocks[index];
    let rest_stmts = block.stmts.split_off(at + 1);
    let rest_spans = block.spans.split_off(at + 1);
    block.stmts.pop();
    block.spans.pop();
    let term = std::mem::replace(&mut block.term, Terminator::Goto(entry));
    let term_span = std::mem::replace(&mut block.term_span, span);
    let passed = pass(callee, first, args);
    block.spans.extend(std::iter::repeat_n(span, passed.len()));
    block.stmts.extend(passed);

    // The callee's blocks, each `Return` now a jump to the block after.
    let mut blocks = Vec::with_capacity(added);
    for from in &callee.blocks {
        let stmts = copy_stmts(body, callee, first, from);
        let mut term = from.terminator().clone();
        visit::term(&mut term, &mut |place| rebase(body, callee, first, place));
        term.retarget(|target| BlockId::new(target.index() + entry.index()));
        if term == Terminator::Return {
            term = Terminator::Goto(after);
        }
        let spans = vec![span; stmts.len()];
        blocks.push(Block { stmts, spans, term, term_span: span });
    }

    // The block after: the result, then the rest of the split block.
    let mut stmts = vec![result(first, dest)];
    stmts.extend(rest_stmts);
    let mut spans = vec![span];
    spans.extend(rest_spans);
    blocks.push(Block { stmts, spans, term, term_span });
    body.blocks.splice(entry.index()..entry.index(), blocks);
}

/// Rewrites every `(*r).x` whose `r` always holds `&p` as `p.x`, and
/// removes the assignments of such `r` that nothing reads any more.
fn forward(body: &mut Body) {
    let count = body.locals.len();
    // Where each local is assigned as a whole, and how often; and whether
    // anything borrows or writes the local itself, past which its value
    // is not known.
    let mut assigned = vec![0u32; count];
    let mut defs: Vec<Option<(usize, usize)>> = vec![None; count];
    let mut pinned = vec![false; count];
    for (b, block) in body.blocks.iter().enumerate() {
        for (s, stmt) in block.stmts.iter().enumerate() {
            let Stmt::Assign(dest, value) = stmt else { continue };
            match dest.as_local() {
                Some(local) => {
                    assigned[local.index()] += 1;
                    defs[local.index()] = Some((b, s));
                }
                None => pin(body, dest, &mut pinned),
            }
            if let Rvalue::Ref { place, .. } | Rvalue::SubSlice { place, .. } = value {
                pin(body, place, &mut pinned);
            }
        }
    }

    // The place each candidate always refers to, found by following
    // copies until nothing changes.
    let mut target: Vec<Option<Place>> = vec![None; count];
    let mut changed = true;
    while changed {
        changed = false;
        for index in (body.arg_count + 1)..count {
            let Some((b, s)) = defs[index] else { continue };
            if (assigned[index] != 1) || pinned[index] || target[index].is_some() {
                continue;
            }
            let Stmt::Assign(_, value) = &body.blocks[b].stmts[s] else { continue };
            let found = match value {
                Rvalue::Ref { place, .. }
                    if fields_of_local(body, place) && (place.base != Base::Local(Local::new(index))) =>
                {
                    Some(*place)
                }
                Rvalue::Use(Operand::Copy(from) | Operand::Move(from)) => {
                    from.as_local().and_then(|from| target[from.index()])
                }
                _ => None,
            };
            if found.is_some() {
                target[index] = found;
                changed = true;
            }
        }
    }
    if target.iter().all(Option::is_none) {
        return;
    }

    // Every `(*r).x` with a target becomes the target followed by `.x`.
    let mut blocks = std::mem::take(&mut body.blocks);
    let mut rewrite = |place: &mut Place| {
        let Base::Local(local) = place.base else { return };
        let Some(to) = target[local.index()] else { return };
        let projs = body.projs(*place);
        if projs.first() != Some(&Proj::Deref) {
            return;
        }
        let joined: Vec<Proj> = body.projs(to).iter().chain(&projs[1..]).copied().collect();
        *place = body.place(to.base, joined);
    };
    for block in &mut blocks {
        for stmt in &mut block.stmts {
            visit::stmt(stmt, &mut rewrite);
        }
        visit::term(&mut block.term, &mut rewrite);
    }
    body.blocks = blocks;

    // Remove the assignments of targeted locals nothing reads, until none
    // is left: removing one may leave the local it copied unread. A
    // targeted local is assigned once, so its one assignment goes.
    let mut dead = vec![false; count];
    loop {
        let reads = reads(body, &dead);
        let mut removed = false;
        for index in 0..count {
            if target[index].is_some() && !dead[index] && (reads[index] == 0) {
                dead[index] = true;
                removed = true;
            }
        }
        if !removed {
            break;
        }
    }
    for block in &mut body.blocks {
        let stmts = std::mem::take(&mut block.stmts);
        let spans = std::mem::take(&mut block.spans);
        (block.stmts, block.spans) = stmts
            .into_iter()
            .zip(spans)
            .filter(|(stmt, _)| !assigns(stmt, &dead))
            .unzip();
    }
}

/// Whether `stmt` assigns a whole local marked in `locals`.
fn assigns(stmt: &Stmt, locals: &[bool]) -> bool {
    match stmt {
        Stmt::Assign(dest, _) => dest.as_local().is_some_and(|local| locals[local.index()]),
        Stmt::Check { .. } => false,
    }
}

/// Marks the local `place` starts at, unless the place goes through a
/// reference first, as one whose value is not known.
fn pin(body: &Body, place: &Place, pinned: &mut [bool]) {
    if let Base::Local(local) = place.base
        && body.projs(*place).first() != Some(&Proj::Deref)
    {
        pinned[local.index()] = true;
    }
}

/// Whether `place` is a local followed by nothing but fields, whose
/// address is fixed.
fn fields_of_local(body: &Body, place: &Place) -> bool {
    matches!(place.base, Base::Local(_)) && body.projs(*place).iter().all(|proj| matches!(proj, Proj::Field(_)))
}

/// How often each local is read: as the start of a place anywhere but
/// the whole destination of an assignment, or as an index. Assignments of
/// the locals marked in `dead` are skipped, since they are going.
fn reads(body: &mut Body, dead: &[bool]) -> Vec<u32> {
    let mut reads = vec![0u32; body.locals.len()];
    let mut blocks = std::mem::take(&mut body.blocks);
    let mut count = |place: &mut Place| {
        if let Base::Local(local) = place.base {
            reads[local.index()] += 1;
        }
        for proj in body.projs(*place) {
            if let Proj::Index(local) = proj {
                reads[local.index()] += 1;
            }
        }
    };
    for block in &mut blocks {
        for stmt in &mut block.stmts {
            match stmt {
                _ if assigns(stmt, dead) => {}
                Stmt::Assign(dest, value) => {
                    if dest.as_local().is_none() {
                        count(dest);
                    }
                    visit::rvalue(value, &mut count);
                }
                Stmt::Check { .. } => visit::stmt(stmt, &mut count),
            }
        }
        visit::term(&mut block.term, &mut count);
    }
    body.blocks = blocks;
    reads
}
