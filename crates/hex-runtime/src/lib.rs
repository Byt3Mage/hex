use hex_vm::{Flow, FunctionId, HeapVM, HostCtx, ModuleId, ModuleSet, RunOutcome, Syscode, unpack_fn_ref, word};

use crate::task::{Scheduler, TaskId, TaskState};

pub mod allocator;
pub mod task;
//pub mod gc;
//pub mod metadata;

pub const ABORT_UNKNOWN: u8 = 0;
pub const ABORT_OOM: u8 = 1;
pub const ABORT_TIMEOUT: u8 = 2;
pub const ABORT_DEADLOCK: u8 = 3;

// Syscodes this runtime's ABI defines.
pub mod syscode {
    use hex_vm::Syscode;
    pub const SPAWN_TASK: Syscode = 0; // (fn_ref, ...args) -> TaskId
    pub const AWAIT_TASK: Syscode = 1; // (task_id) -> the awaited task's return values
}

pub struct Host<'m> {
    scheduler: Scheduler<'m>,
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
            _ => Err(hex_vm::Error::UnknownSys(code)),
        }
    }
}

impl<'m> Host<'m> {
    fn run_to_completion(&mut self, mem: &mut [u8]) -> Result<(), hex_vm::Error> {
        let mut vm = HeapVM::new(0);
        let set = self.scheduler.set;

        while let Some(task_id) = self.scheduler.ready.pop_front() {
            self.scheduler.current = Some(task_id);

            let task = &mut self.scheduler.tasks[task_id];
            task.state = TaskState::Running;
            std::mem::swap(&mut task.vm, &mut vm);

            let outcome = hex_vm::run(vm.runner(), set, self, mem)?;

            let task = &mut self.scheduler.tasks[task_id];
            std::mem::swap(&mut task.vm, &mut vm);

            match outcome {
                RunOutcome::Completed => self.scheduler.complete(task_id)?,
                RunOutcome::Suspended => {}
                RunOutcome::OutOfBudget => {
                    // Time slice used up: requeue behind the other ready tasks.
                    task.state = TaskState::Ready;
                    self.scheduler.ready.push_back(task_id);
                }
                RunOutcome::Trapped(f) => {
                    eprintln!("task {task_id:#?} trapped: {f}");
                    self.scheduler.complete(task_id)?;
                }
            }
        }
        Ok(())
    }
}

pub struct Runtime<'m> {
    host: Host<'m>,
    memory: Vec<u8>,
}

impl<'m> Runtime<'m> {
    pub fn new(set: ModuleSet<'m>, memory_size: usize) -> Self {
        Self {
            memory: vec![0; memory_size],
            host: Host { scheduler: Scheduler::new(set) },
        }
    }

    pub fn execute(&mut self, module: ModuleId, func: FunctionId, args: &[word]) -> Result<(), hex_vm::Error> {
        // Clear previous state.
        self.host.scheduler.reset();
        // Spawn the root task at the entry point.
        let root_id = self.host.scheduler.new_task(module, func, args)?;
        self.host.scheduler.tasks[root_id].state = TaskState::Ready;
        self.host.scheduler.ready.push_back(root_id);
        self.host.run_to_completion(&mut self.memory)
    }
}
