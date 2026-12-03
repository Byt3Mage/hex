use std::collections::VecDeque;

use hex_vm::{AsWord, FunctionId, HeapVM, ModuleId, ModuleSet, Reg, word};
use slotmap::{Key, KeyData, SlotMap};
use smallvec::{SmallVec, smallvec};

slotmap::new_key_type! {
    pub struct TaskId;
}

impl AsWord for TaskId {
    fn from_word(w: word) -> Self {
        TaskId::from(KeyData::from_ffi(u64::from_word(w)))
    }

    fn into_word(self) -> word {
        self.data().as_ffi() as word
    }
}

pub enum TaskState {
    Pending,
    Ready,
    Running,
    Waiting,
    Done,
}

/// A task's shadow stack, `[lo, hi)`, growing down from `hi`. `sp` holds the stack pointer
/// while the task is not running.
#[derive(Clone, Copy)]
pub struct Stack {
    pub lo: usize,
    pub hi: usize,
    pub sp: usize,
}

pub struct Task {
    pub(crate) vm: HeapVM,
    /// Assigned the first time the task runs.
    pub(crate) stack: Option<Stack>,
    pub(crate) state: TaskState,
    pub(crate) joiners: SmallVec<[TaskId; 4]>,
    pub(crate) resume_into: Option<(usize, Reg)>,
}

pub struct Scheduler<'m> {
    pub(crate) set: ModuleSet<'m>,
    pub(crate) tasks: SlotMap<TaskId, Task>,
    pub(crate) ready: VecDeque<TaskId>,
    pub(crate) current: Option<TaskId>,
}

impl<'m> Scheduler<'m> {
    pub fn new(set: ModuleSet<'m>) -> Self {
        Self {
            set,
            tasks: SlotMap::with_key(),
            ready: VecDeque::new(),
            current: None,
        }
    }

    pub fn reset(&mut self) {
        self.tasks.clear();
        self.ready.clear();
        self.current = None;
    }

    pub fn new_task(&mut self, module: ModuleId, func: FunctionId, args: &[word]) -> Result<TaskId, hex_vm::Error> {
        Ok(self.tasks.insert(Task {
            vm: HeapVM::from_entry(self.set, module, func, args, 1024)?,
            stack: None,
            state: TaskState::Pending,
            joiners: smallvec![],
            resume_into: None,
        }))
    }

    /// A task finished. Capture its returns, mark Done, wake all joiners.
    pub fn complete(&mut self, tid: TaskId) -> Result<(), hex_vm::Error> {
        let task = &mut self.tasks[tid];
        let frame = task.vm.current_frame();
        let (_, _, func) = self.set.resolve(frame.module, frame.id)?;
        let nret = func.nret as usize;
        let result = SmallVec::<[word; 4]>::from(task.vm.registers(..nret));
        let joiners = std::mem::take(&mut task.joiners);

        task.state = TaskState::Done;

        for j in joiners {
            self.wake(j, &result);
        }
        Ok(())
    }

    /// Deliver a result into a blocked task's saved return window and ready it.
    fn wake(&mut self, tid: TaskId, result: &[word]) {
        let task = &mut self.tasks[tid];
        if let Some((base, nret)) = task.resume_into.take() {
            let n = nret as usize;
            task.vm.registers_mut(base..(base + n)).copy_from_slice(&result[..n]);
        }
        task.state = TaskState::Ready;
        self.ready.push_back(tid);
    }
}
