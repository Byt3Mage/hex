use hex_vm::{Flow, FunctionId, HeapVM, HostCtx, ModuleId, ModuleSet, RunOutcome, Syscode, Trap, unpack_fn_ref, word};

use crate::{
    allocator::Allocator,
    gc::{Gc, ShapeTable},
    task::{Scheduler, Stack, TaskId, TaskState},
};

pub mod allocator;
pub mod gc;
pub mod task;
#[cfg(test)]
mod tests;

pub const ABORT_UNKNOWN: u8 = 0;
pub const ABORT_OOM: u8 = 1;
pub const ABORT_TIMEOUT: u8 = 2;
pub const ABORT_DEADLOCK: u8 = 3;

// Syscodes this runtime's ABI defines.
pub mod syscode {
    use hex_vm::Syscode;
    pub const SPAWN_TASK: Syscode = 0; // (fn_ref, ...args) -> TaskId
    pub const AWAIT_TASK: Syscode = 1; // (task_id) -> the awaited task's return values
    pub const GC_COLLECT: Syscode = 2; // () -> (); a full collection runs before the caller resumes
}

#[derive(thiserror::Error, Debug)]
pub enum Error {
    #[error(transparent)]
    Vm(#[from] hex_vm::Error),
    /// Memory is too small for the heap, or the collector's metadata in memory is inconsistent.
    #[error("collector: {0}")]
    Gc(#[from] Trap),
}

#[derive(Clone, Debug)]
pub struct Config {
    pub memory_size: usize,
    /// Shadow-stack bytes per task, rounded up to whole heap pages.
    pub stack_size: usize,
    pub gc: gc::Config,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            memory_size: 16 << 20,
            stack_size: 64 << 10,
            gc: gc::Config::default(),
        }
    }
}

pub struct Host<'m> {
    scheduler: Scheduler<'m>,
    /// Set by `GC_COLLECT`; the collection runs once `run` has returned.
    collect: bool,
}

impl<'m> hex_vm::Host for Host<'m> {
    fn syscall(&mut self, code: Syscode, mut ctx: HostCtx) -> Result<Flow, hex_vm::Error> {
        match code {
            syscode::SPAWN_TASK => {
                let [f, args @ ..] = ctx.args() else { panic!("invalid spawn args") };
                let (module, func) = unpack_fn_ref(*f);
                let task_id = self.scheduler.new_task(module, func, args)?;
                ctx.ret(0, task_id)?;
                Ok(Flow::Continue)
            }
            syscode::AWAIT_TASK => {
                let task_id: TaskId = ctx.arg(0)?;
                let task = &mut self.scheduler.tasks[task_id];

                match task.state {
                    TaskState::Ready | TaskState::Running | TaskState::Waiting => {
                        // Still running: the caller waits below.
                    }
                    TaskState::Done => {
                        // Already finished: return its results and continue immediately.
                        let nret = ctx.nrets() as usize;
                        ctx.rets().copy_from_slice(task.vm.registers(..nret));
                        return Ok(Flow::Continue);
                    }
                    TaskState::Pending => {
                        // Not yet scheduled: mark ready and queue it.
                        task.state = TaskState::Ready;
                        self.scheduler.ready.push_back(task_id);
                    }
                }

                // Register the current task as a joiner and block it.
                if let Some(curr_id) = self.scheduler.current {
                    task.joiners.push(curr_id);
                    let curr_task = &mut self.scheduler.tasks[curr_id];
                    curr_task.state = TaskState::Waiting;
                    curr_task.resume_into = Some((ctx.arg_base(), ctx.nrets()));
                }

                Ok(Flow::Suspend)
            }
            syscode::GC_COLLECT => {
                // Collection needs memory and every task's registers, which a syscall cannot
                // reach, so the task suspends and the scheduler collects.
                self.collect = true;
                Ok(Flow::Suspend)
            }
            _ => Err(hex_vm::Error::UnknownSys(code)),
        }
    }
}

impl<'m> Host<'m> {
    fn run_to_completion(&mut self, mem: &mut [u8], stack_size: usize) -> Result<(), Error> {
        let mut vm = HeapVM::new(0);
        let set = self.scheduler.set;

        while let Some(task_id) = self.scheduler.ready.pop_front() {
            // A task gets its shadow stack the first time it runs, because spawning happens in
            // a syscall, which cannot reach memory.
            let stack = match self.scheduler.tasks[task_id].stack {
                Some(stack) => stack,
                None => match Gc::open(mem)?.alloc_stack(stack_size)? {
                    Some((lo, hi)) => Stack { lo, hi, sp: hi },
                    None => {
                        eprintln!("task {task_id:#?} trapped: {}", Trap::Abort(ABORT_OOM));
                        self.scheduler.complete(task_id)?;
                        continue;
                    }
                },
            };
            Gc::open(mem)?.set_stack(stack.sp, stack.lo)?;

            self.scheduler.current = Some(task_id);
            let task = &mut self.scheduler.tasks[task_id];
            task.stack = Some(stack);
            task.state = TaskState::Running;
            std::mem::swap(&mut task.vm, &mut vm);

            let outcome = hex_vm::run(vm.runner(), set, self, mem)?;

            let task = &mut self.scheduler.tasks[task_id];
            std::mem::swap(&mut task.vm, &mut vm);
            task.stack = Some(Stack { sp: Gc::open(mem)?.stack_pointer()?, ..stack });

            match outcome {
                RunOutcome::Completed => self.finish_task(mem, task_id)?,
                RunOutcome::Suspended => {
                    if std::mem::take(&mut self.collect) {
                        self.full_collection(mem)?;
                        self.scheduler.tasks[task_id].state = TaskState::Ready;
                        self.scheduler.ready.push_front(task_id);
                    }
                }
                RunOutcome::OutOfBudget => {
                    // Time slice used up: requeue behind the other ready tasks.
                    task.state = TaskState::Ready;
                    self.scheduler.ready.push_back(task_id);
                }
                RunOutcome::Trapped(f) => {
                    eprintln!("task {task_id:#?} trapped: {f}");
                    self.finish_task(mem, task_id)?;
                }
            }

            // Allocation crossed the collection threshold during the slice: start a cycle now,
            // while every task is stopped and its roots can be read.
            if Gc::open(mem)?.take_request()? {
                self.start_cycle(mem)?;
            }
        }
        Ok(())
    }

    fn finish_task(&mut self, mem: &mut [u8], task_id: TaskId) -> Result<(), Error> {
        if let Some(stack) = self.scheduler.tasks[task_id].stack.take() {
            Gc::open(mem)?.free_stack(stack.lo)?;
        }
        Ok(self.scheduler.complete(task_id)?)
    }

    fn start_cycle(&self, mem: &mut [u8]) -> Result<(), Error> {
        let mut gc = Gc::open(mem)?;
        if gc.begin_cycle()? {
            self.mark_roots(&mut gc)?;
        }
        Ok(())
    }

    /// Finishes the running cycle, then runs a complete one, so every object unreachable now
    /// is freed.
    fn full_collection(&self, mem: &mut [u8]) -> Result<(), Error> {
        let mut gc = Gc::open(mem)?;
        gc.finish()?;
        gc.begin_cycle()?;
        self.mark_roots(&mut gc)?;
        gc.finish()?;
        Ok(())
    }

    /// Marks every task's live registers and shadow stack. Registers above the current
    /// frame's window are stale and are skipped. Finished tasks keep their result registers,
    /// which awaiting tasks still read.
    fn mark_roots(&self, gc: &mut Gc) -> Result<(), Error> {
        for (_, task) in &self.scheduler.tasks {
            let frame = task.vm.current_frame();
            if frame.id != FunctionId::MAX {
                let (_, _, func) = self.scheduler.set.resolve(frame.module, frame.id)?;
                let regs = task.vm.registers(..);
                let top = (frame.base + (func.nreg as usize)).min(regs.len());
                for &w in &regs[..top] {
                    gc.mark_root(w)?;
                }
            }
            if let Some(stack) = task.stack {
                gc.mark_range(stack.sp.clamp(stack.lo, stack.hi), stack.hi)?;
            }
        }
        Ok(())
    }
}

pub struct Runtime<'m> {
    host: Host<'m>,
    memory: Vec<u8>,
    shapes: Vec<u8>,
    config: Config,
}

impl<'m> Runtime<'m> {
    pub fn new(set: ModuleSet<'m>, config: Config, shapes: &ShapeTable) -> Self {
        Self {
            memory: vec![0; config.memory_size],
            shapes: shapes.encode(),
            host: Host { scheduler: Scheduler::new(set), collect: false },
            config,
        }
    }

    pub fn execute(&mut self, module: ModuleId, func: FunctionId, args: &[word]) -> Result<(), Error> {
        // Clear previous state. Every execution starts from an empty heap.
        self.host.scheduler.reset();
        self.host.collect = false;
        let mut allocator = Allocator::new(gc::RESERVED);
        Gc::init(&mut self.memory, &mut allocator, &self.shapes, &self.config.gc)?;

        // Spawn the root task at the entry point.
        let root_id = self.host.scheduler.new_task(module, func, args)?;
        self.host.scheduler.tasks[root_id].state = TaskState::Ready;
        self.host.scheduler.ready.push_back(root_id);
        self.host.run_to_completion(&mut self.memory, self.config.stack_size)
    }
}
