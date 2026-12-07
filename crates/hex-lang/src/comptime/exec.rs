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
        if let Some(result) = self.foreign(instance, &args) {
            return result;
        }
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
        if self.runnable.contains(&instance) {
            return Ok(());
        }
        let data = self.db.instances.get(instance);
        let Some(owner) = data.owner() else { return Ok(()) };
        match data.item {
            // Checked on its own, apart from the body that holds it, which
            // may be the one being checked.
            Item::Comptime(key) => {
                if self.db.typed_comptime(key).has_errors() {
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
                            !self.db.fn_sig(owner).diagnostics.is_empty() || self.db.typed_body(owner).has_errors()
                        }
                        _ => self.db.typed_body(owner).has_errors(),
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
            None => {
                self.runnable.insert(instance);
                Ok(())
            }
        }
    }

    /// The plan of `instance`'s calls, made at its first.
    fn plan(&mut self, instance: InstanceId) -> Rc<Plan> {
        if let Some(plan) = self.plans.get(&instance) {
            return plan.clone();
        }
        let body = self.db.mir_body(instance);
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
        plan
    }

    fn run_body(&mut self, instance: InstanceId, args: Vec<Vec<u8>>) -> Result<Vec<u8>, ComptimeError> {
        let plan = self.plan(instance);
        let file = match self.db.instances.get(instance).item {
            Item::Comptime(key) => Some(self.db.def(key.owner).file),
            _ => self.db.instances.get(instance).owner().map(|def| self.db.def(def).file),
        };
        let locals = (plan.body.locals.iter().zip(&plan.sizes))
            .map(|(decl, &size)| self.memory.alloc(size, ObjectKind::Local, ObjectTy::Value(decl.ty)))
            .collect();
        let frame = Frame { body: plan.body.clone(), locals };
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
        let result = self.memory.read(frame.local(0), plan.sizes[0]).to_vec();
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
