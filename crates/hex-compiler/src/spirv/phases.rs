//! An entry point with several phases. Each phase is a function, and this writes the one that calls
//! them in turn. Between two, every thread of the group waits for the others, and sees what they
//! wrote.
//!
//! A phase gives whether a check failed in it. Then no thread of the group begins the next one: the
//! thread says so in memory of the group, and all look there once each of them is done. Each phase
//! has a place of its own for that, since a fast thread may fail in the next phase before a slow
//! one has looked.

use super::module::{Id, Module, Ty, op, order, push, scope, storage};

/// A phase that is written
pub struct Phase {
    pub function: Id,
    /// It gives whether a check failed, since one may.
    pub gives_failed: bool,
    /// It writes memory of the GPU.
    pub writes: bool,
}

/// The function that runs `phases`. What it uses outside of it is added to `interface`.
pub fn join(module: &mut Module, phases: &[Phase], interface: &mut Vec<Id>) -> Id {
    if let [one] = phases {
        return one.function;
    }
    let mut out = Vec::new();
    let (group, relaxed) = (module.number(Ty::U32, scope::GROUP.into()), module.number(Ty::U32, 0));
    for (index, phase) in phases.iter().enumerate() {
        let (ty, given) = (module.result(phase.gives_failed), module.id());
        push(&mut out, op::FUNCTION_CALL, &[ty.0, given.0, phase.function.0]);
        if (index + 1) == phases.len() {
            break;
        }
        let word = module.ty(Ty::U32);
        let failed = phase.gives_failed.then(|| {
            let zero = module.zeros(word);
            module.variable(storage::WORKGROUP, word, Some(zero))
        });
        if let Some(failed) = failed {
            interface.push(failed);
            let one = module.number(Ty::U32, 1);
            let words = [failed.0, group.0, relaxed.0, one.0];
            when(module, &mut out, given, op::ATOMIC_STORE, &words);
        }
        let mut orders = order::ACQUIRE_RELEASE | order::GROUP_MEMORY | order::AVAILABLE | order::VISIBLE;
        // What no phase wrote needs no order.
        if phases[..=index].iter().any(|phase| phase.writes) {
            orders |= order::MEMORY;
        }
        let orders = module.number(Ty::U32, orders.into());
        push(&mut out, op::CONTROL_BARRIER, &[group.0, group.0, orders.0]);
        if let Some(failed) = failed {
            let (bool, count, is_over) = (module.ty(Ty::Bool), module.id(), module.id());
            push(
                &mut out,
                op::ATOMIC_LOAD,
                &[word.0, count.0, failed.0, group.0, relaxed.0],
            );
            push(&mut out, op::I_NOT_EQUAL, &[bool.0, is_over.0, count.0, relaxed.0]);
            when(module, &mut out, is_over, op::RETURN, &[]);
        }
    }
    push(&mut out, op::RETURN, &[]);
    let function = module.id();
    module.function(function, false, &[], &out);
    function
}

/// Writes one instruction for the threads for which `test` is true.
fn when(module: &mut Module, out: &mut Vec<u32>, test: Id, op: u32, words: &[u32]) {
    let (yes, end) = (module.id(), module.id());
    push(out, op::SELECTION_MERGE, &[end.0, 0]);
    push(out, op::BRANCH_CONDITIONAL, &[test.0, yes.0, end.0]);
    push(out, op::LABEL, &[yes.0]);
    push(out, op, words);
    if op != op::RETURN {
        push(out, op::BRANCH, &[end.0]);
    }
    push(out, op::LABEL, &[end.0]);
}
