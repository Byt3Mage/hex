//! Running bodies: one call at a time, statement by statement. Each call
//! gets a fresh object per local, sized by the local's layout; arguments
//! are written into `_1` to `_n`, and the result is read from `_0` at
//! `return`. A local whose address is taken is kept after its call, since
//! a reference to it may outlive the call; every other local's object is
//! made over for a later call's local. The step limit and `MEMORY_LIMIT`
//! bound how much one evaluation can allocate.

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
        instance::{self, Item},
        operand::Operand,
        place::{Base, Proj},
        stmt::{Rvalue, Stmt, Terminator},
    },
    resolve::DefKind,
    sema::tables::attributes::ForeignKind,
};

/// One running call: its body and an object per local.
pub(super) struct Frame {
    pub body: Rc<Body>,
    pub locals: Box<[ObjectId]>,
}

/// What every call of one instance needs, worked out at its first: its
/// body, the size of each local, and whether each local's address is ever
/// taken, so its object is kept after the call, which may still hold it.
pub(super) struct Plan {
    body: Rc<Body>,
    sizes: Box<[u64]>,
    kept: Box<[bool]>,
}

impl Frame {
    /// The address of local `index`, or `None` when the body has no such
    /// local, which `mir::verify` rules out.
    pub fn local(&self, index: usize) -> Option<Address> {
        self.locals.get(index).map(|&object| Address::new(object, 0))
    }
}

impl Machine<'_> {
    /// Runs `instance` with `args` and gives the bytes of its result.
    pub(super) fn run(&mut self, instance: InstanceId, args: Vec<Vec<u8>>) -> Result<Vec<u8>, ComptimeError> {
        if let Some(result) = self.foreign(instance, &args) {
            return result;
        }
        let plan = self.plan(instance)?;
        if self.depth == self.depth_limit {
            return self.fail(ComptimeErrorKind::DepthLimit { limit: self.depth_limit });
        }
        self.depth += 1;
        // Each call the program nests is a Rust call here, so the stack is
        // grown as it runs low: `depth_limit` calls fit whatever stack the
        // compiler was started on, a test thread's 2 MiB included.
        let result = crate::stack::deep(|| self.run_body(instance, &plan, args));
        self.depth -= 1;
        result
    }

    /// A `#[native]` or `#[syscall]` function has no body: the runtime's
    /// own ones in `core` that the compiler implements run here
    /// (`tables::intrinsics::foreign`), and every other is refused. `None`
    /// for an instance with a body.
    fn foreign(&mut self, instance: InstanceId, args: &[Vec<u8>]) -> Option<Result<Vec<u8>, ComptimeError>> {
        let (kind, def) = crate::mir::mono::foreign(self.db, instance)?;
        let found = self.db.core_name(def).and_then(super::tables::intrinsics::foreign);
        let Some(run) = found else {
            let kind = match kind {
                ForeignKind::Native => "native",
                ForeignKind::Syscall => "syscall",
            };
            let what = format!("the {kind} `{}`", crate::sema::items::path(self.db, def));
            return Some(self.fail(ComptimeErrorKind::NotAtCompileTime { what }));
        };
        let (tys, ret) = crate::mir::instance::signature(self.db, instance);
        Some(run(
            self,
            super::tables::intrinsics::Call { args: args.to_vec(), tys: tys.into_vec(), ret },
        ))
    }

    /// A body is run only once it is checked and its checks passed. One
    /// still being checked or lowered further up is the evaluation's own
    /// caller: the value depends on itself. One with errors, from name
    /// resolution, parsing or checking, cannot be lowered; its errors are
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
                let typed = self.db.typed_comptime(key);
                if let Some(reported) = self.db.body_errors(&typed) {
                    return self.fail(ComptimeErrorKind::Broken(reported));
                }
                if self.db.is_active(QueryFrame::TypedInstance(instance)) {
                    return self.fail(ComptimeErrorKind::ConstCycle);
                }
            }
            _ => {
                let checked = self.db.instances.intern(data.holder());
                let active = self.db.is_active(QueryFrame::TypedBody(owner))
                    || self.db.is_active(QueryFrame::TypedInstance(checked))
                    || self.db.is_active(QueryFrame::MirBody(instance));
                if active {
                    return self.fail(ComptimeErrorKind::ConstCycle);
                }
                let resolved = self.db.resolve_def(owner);
                let mut broken = self.db.reported_in(&resolved.diagnostics);
                if broken.is_none() && self.db.def(owner).kind == DefKind::Fn {
                    let sig = self.db.fn_sig(owner);
                    broken = self.db.reported_in(&sig.diagnostics);
                }
                if broken.is_none() {
                    let body = self.db.typed_body(owner);
                    broken = self.db.body_errors(&body);
                }
                if let Some(reported) = broken {
                    return self.fail(ComptimeErrorKind::Broken(reported));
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

    /// The plan of `instance`'s calls, made at its first once its body is
    /// checked (`refuse_unchecked`) and move-checked (`Db::checked_body`):
    /// no other body runs.
    fn plan(&mut self, instance: InstanceId) -> Result<Rc<Plan>, ComptimeError> {
        if let Some(plan) = self.plans.get(&instance) {
            return Ok(plan.clone());
        }
        self.refuse_unchecked(instance)?;
        // Its move errors, or the internal error that broke it, are kept
        // with the database, which reports them.
        let body = match self.db.checked_body(instance) {
            Ok(body) => body,
            Err(unchecked) => return self.fail(ComptimeErrorKind::Broken(unchecked.reported)),
        };
        let sizes = body.locals.iter().map(|decl| self.size(decl.ty)).collect();
        // A local's address is taken only by `&` and `&x[a..b]` on a place
        // held in it, rather than reached through a reference.
        let mut kept = vec![false; body.locals.len()].into_boxed_slice();
        for block in &body.blocks {
            for stmt in &block.stmts {
                let Stmt::Assign(_, Rvalue::Ref { place, .. } | Rvalue::SubSlice { place, .. }) = stmt else {
                    continue;
                };
                if let Base::Local(local) = place.base
                    && !body.projs(*place).contains(&Proj::Deref)
                {
                    kept[local.index()] = true;
                }
            }
        }
        let plan = Rc::new(Plan { body, sizes, kept });
        self.plans.insert(instance, plan.clone());
        Ok(plan)
    }

    fn run_body(&mut self, instance: InstanceId, plan: &Plan, args: Vec<Vec<u8>>) -> Result<Vec<u8>, ComptimeError> {
        let owner = match self.db.instances.get(instance).item {
            Item::Comptime(key) => Some(key.owner),
            _ => self.db.instances.get(instance).owner(),
        };
        let file = owner.map(|def| self.db.def(def).file);
        let in_core = owner.is_some_and(|def| self.db.def(def).package == self.db.core_package());
        // A call whose locals do not fit traps, as running out of memory
        // does at run time.
        let mut locals = Vec::with_capacity(plan.body.locals.len());
        for (decl, &size) in plan.body.locals.iter().zip(&plan.sizes) {
            locals.push(self.alloc(size, ObjectKind::Local, ObjectTy::Value(decl.ty))?);
        }
        let frame = Frame { body: plan.body.clone(), locals: locals.into() };
        // `mir::verify` checked that `_1` to `_n` are the arguments, and
        // the caller passed one value of each parameter's type.
        if args.len() != plan.body.arg_count {
            return self.verified(None);
        }
        for (index, arg) in args.iter().enumerate() {
            let Some(at) = frame.local(index + 1) else { return self.verified(None) };
            self.write(at, arg)?;
        }
        let saved = (self.at, self.in_core, self.user_at);
        self.in_core = in_core;
        let mut block = BlockId::ENTRY;
        loop {
            // `mir::verify` checked that every jump names a block, and that
            // each block is finished.
            let Some(data) = frame.body.blocks.get(block.index()) else { return self.verified(None) };
            let Some(term) = data.term.as_ref() else { return self.verified(None) };
            for (stmt, &span) in data.stmts.iter().zip(&data.spans) {
                self.at = (file, span);
                if !in_core {
                    self.user_at = self.at;
                }
                self.step()?;
                self.stmt(&frame, stmt)?;
            }
            self.at = (file, data.term_span);
            if !in_core {
                self.user_at = self.at;
            }
            self.step()?;
            match self.terminator(&frame, term)? {
                Some(next) => block = next,
                None => break,
            }
        }
        (self.at, self.in_core, self.user_at) = saved;
        let (Some(result_at), Some(&result_size)) = (frame.local(0), plan.sizes.first()) else {
            return self.verified(None);
        };
        let result = self.read(result_at, result_size)?;
        // A local whose address does not outlive the call is never read
        // again, so its object is made over for a later call's local.
        for (&local, &kept) in frame.locals.iter().zip(&plan.kept) {
            if !kept {
                self.memory.release(local);
            }
        }
        Ok(result)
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
                let ty = self.place_ty(frame, dest)?;
                let bytes = self.rvalue(frame, rvalue, ty)?;
                let at = self.place(frame, dest)?;
                self.write(at.addr, &bytes)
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

    /// An operand of type `bool`, which `mir::verify` checked it is.
    fn bool(&mut self, frame: &Frame, operand: &Operand) -> Result<bool, ComptimeError> {
        let byte = self.operand(frame, operand)?.first().copied();
        Ok(self.verified(byte)? != 0)
    }
}
