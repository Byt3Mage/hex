//! Running bodies: one call at a time, statement by statement. Each call
//! gets a fresh object per local, sized by the local's layout; arguments
//! are written into `_1` to `_n`, and the result is read from `_0` at
//! `return`. Locals are never freed: a reference to one may be kept past
//! its call, as escape analysis allows at run time, and the step limit
//! bounds how much one evaluation can allocate.

use std::rc::Rc;

use super::{
    Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    memory::{Address, ObjectId, ObjectKind, ObjectTy, word},
};
use crate::{
    db::QueryFrame,
    diagnostics::DiagnosticKind,
    mir::{
        InstanceId,
        body::{BlockId, Body},
        instance::{self, Instance, Item},
        operand::Operand,
        stmt::{Stmt, Terminator},
    },
    resolve::DefKind,
};

/// One running call: its body and an object per local.
pub(super) struct Frame {
    pub body: Rc<Body>,
    pub locals: Box<[ObjectId]>,
}

impl Frame {
    /// The address of local `index`.
    pub fn local(&self, index: usize) -> Address {
        Address::new(self.locals[index], 0)
    }
}

/// The stack left below which a call grows the stack, and by how much.
const STACK_RED_ZONE: usize = 256 << 10;
const STACK_GROWTH: usize = 4 << 20;

impl Machine<'_> {
    /// Runs `instance` with `args` and gives the bytes of its result.
    pub(super) fn run(&mut self, instance: InstanceId, args: Vec<Vec<u8>>) -> Result<Vec<u8>, ComptimeError> {
        self.refuse_host(instance)?;
        self.refuse_unchecked(instance)?;
        if self.depth == self.depth_limit {
            return self.fail(ComptimeErrorKind::DepthLimit { limit: self.depth_limit });
        }
        self.depth += 1;
        // Each call the program nests is a Rust call here, so the stack is
        // grown as it runs low: `depth_limit` calls fit whatever stack the
        // compiler was started on, a test thread's 2 MiB included.
        let result = stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || self.run_body(instance, args));
        self.depth -= 1;
        result
    }

    /// A `#[host]` function has no body to run: the embedder supplies it.
    fn refuse_host(&mut self, instance: InstanceId) -> Result<(), ComptimeError> {
        let Item::Def(def) = self.db.instances.get(instance).item else { return Ok(()) };
        if (self.db.def(def).kind == DefKind::Fn) && self.db.fn_sig(def).attrs.host {
            let name = crate::sema::display::def_name(self.db, def);
            return self.fail(ComptimeErrorKind::NotAtCompileTime { what: format!("the host function `{name}`") });
        }
        Ok(())
    }

    /// A body is run only once it is checked and its checks passed. One
    /// still being checked or lowered further up is the evaluation's own
    /// caller: the value depends on itself. One with errors, from name
    /// resolution or from checking, cannot be lowered; its errors are
    /// reported where they are. An instance that
    /// fails for its own arguments (`instance::check`) is refused with
    /// the first of its problems, since nothing else reports it.
    fn refuse_unchecked(&mut self, instance: InstanceId) -> Result<(), ComptimeError> {
        let data = self.db.instances.get(instance);
        let Some(owner) = data.owner() else { return Ok(()) };
        match data.item {
            // Checked on its own, apart from the body that holds it, which
            // may be the one being checked.
            Item::Comptime(key) => {
                if !self.db.typed_comptime(key).diagnostics.is_empty() {
                    return self.fail(ComptimeErrorKind::Broken);
                }
                if self.db.is_active(QueryFrame::TypedInstance(instance)) {
                    return self.fail(ComptimeErrorKind::ConstCycle);
                }
            }
            _ => {
                let checked = match data.item {
                    Item::Closure(_) => self
                        .db
                        .instances
                        .intern(Instance { item: Item::Def(owner), args: data.args }),
                    _ => instance,
                };
                let active = self.db.is_active(QueryFrame::TypedBody(owner))
                    || self.db.is_active(QueryFrame::TypedInstance(checked))
                    || self.db.is_active(QueryFrame::MirBody(instance));
                if active {
                    return self.fail(ComptimeErrorKind::ConstCycle);
                }
                let unresolved = !self.db.resolve_def(owner).diagnostics.is_empty();
                let broken = unresolved
                    || match self.db.def(owner).kind {
                        DefKind::Fn => {
                            !self.db.fn_sig(owner).diagnostics.is_empty()
                                || !self.db.typed_body(owner).diagnostics.is_empty()
                        }
                        _ => !self.db.typed_body(owner).diagnostics.is_empty(),
                    };
                if broken {
                    return self.fail(ComptimeErrorKind::Broken);
                }
            }
        }
        let problems = instance::check(self.db, instance, None);
        let first = problems.at_use.or_else(|| problems.inside.into_iter().next());
        match first {
            Some(problem) => {
                let shown = instance::show(self.db, instance);
                let reason = match problem.kind {
                    DiagnosticKind::Sema(kind) => kind.to_string(),
                    DiagnosticKind::Comptime(kind) => kind.to_string(),
                    other => format!("{other:?}"),
                };
                self.fail(ComptimeErrorKind::BadInstance { instance: shown, reason })
            }
            None => Ok(()),
        }
    }

    fn run_body(&mut self, instance: InstanceId, args: Vec<Vec<u8>>) -> Result<Vec<u8>, ComptimeError> {
        let body = self.db.mir_body(instance);
        let file = match self.db.instances.get(instance).item {
            Item::Comptime(key) => Some(self.db.def(key.owner).file),
            _ => self.db.instances.get(instance).owner().map(|def| self.db.def(def).file),
        };
        let mut locals = Vec::with_capacity(body.locals.len());
        for decl in &body.locals {
            let size = self.size(decl.ty);
            locals.push(self.memory.alloc(size, ObjectKind::Local, ObjectTy::Value(decl.ty)));
        }
        let frame = Frame { body, locals: locals.into() };
        for (index, arg) in args.iter().enumerate() {
            let at = frame.local(index + 1);
            self.memory.write(at, arg);
        }
        let saved = self.at;
        let mut block = BlockId::ENTRY;
        loop {
            let data = &frame.body.blocks[block.index()];
            for (stmt, &span) in data.stmts.iter().zip(&data.spans) {
                self.at = (file, span);
                self.step()?;
                self.stmt(&frame, stmt)?;
            }
            self.at = (file, data.term_span);
            self.step()?;
            match self.terminator(&frame, data.terminator())? {
                Some(next) => block = next,
                None => break,
            }
        }
        self.at = saved;
        let size = self.size(frame.body.locals[0].ty);
        Ok(self.memory.read(frame.local(0), size).to_vec())
    }

    /// Counts one statement or terminator against the limit.
    fn step(&mut self) -> Result<(), ComptimeError> {
        self.steps += 1;
        if self.steps > self.step_limit {
            return self.fail(ComptimeErrorKind::StepLimit { limit: self.step_limit });
        }
        Ok(())
    }

    fn stmt(&mut self, frame: &Frame, stmt: &Stmt) -> Result<(), ComptimeError> {
        match stmt {
            Stmt::Assign(dest, rvalue) => {
                let ty = self.place_ty(frame, dest);
                let bytes = self.rvalue(frame, rvalue, ty)?;
                let at = self.place(frame, dest)?;
                self.memory.write(at.addr, &bytes);
                Ok(())
            }
            Stmt::Check { cond, expected, trap } => match self.bool(frame, cond)? == *expected {
                true => Ok(()),
                false => self.fail(ComptimeErrorKind::Trap(*trap)),
            },
        }
    }

    /// The block to run next, or `None` at `return`.
    fn terminator(&mut self, frame: &Frame, term: &Terminator) -> Result<Option<BlockId>, ComptimeError> {
        match term {
            Terminator::Goto(next) => Ok(Some(*next)),
            Terminator::If { cond, then, otherwise } => match self.bool(frame, cond)? {
                true => Ok(Some(*then)),
                false => Ok(Some(*otherwise)),
            },
            Terminator::Switch { value, cases, otherwise } => {
                let bits = word(&self.operand(frame, value)?);
                let next = cases
                    .iter()
                    .find(|&&(case, _)| case == bits)
                    .map_or(*otherwise, |&(_, next)| next);
                Ok(Some(next))
            }
            Terminator::Return => Ok(None),
            Terminator::Trap(trap) => self.fail(ComptimeErrorKind::Trap(*trap)),
            Terminator::Unreachable => self.fail(ComptimeErrorKind::Unreachable),
        }
    }

    /// An operand of type `bool`.
    fn bool(&mut self, frame: &Frame, operand: &Operand) -> Result<bool, ComptimeError> {
        Ok(self.operand(frame, operand)?[0] != 0)
    }
}
