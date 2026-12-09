//! Where each local of one function lives.
//!
//! Escape analysis (`mir::escape`) decides first: registers, the shadow
//! stack or the heap. Codegen then moves a register local onto the shadow
//! stack when its value is `Memory`, when it is an array indexed by a value
//! known only at run time (registers cannot be indexed), or when linear
//! scan finds no room for it. A `Memory` argument stays where the caller
//! put it and is reached through its address, unless it must outlive the
//! call, in which case it is copied to the heap. A `Memory` result is
//! written straight to the address the caller passed.
//!
//! Registers, from 0: the incoming arguments, which register locals reuse
//! once they are dead; then every other local's registers as linear scan
//! assigns them; then `zero`, which holds 0, and `sp`, which holds the
//! shadow-stack pointer for the whole function; then scratch registers,
//! from `first_scratch` up, for the values a statement works with. A call
//! puts its arguments above every register in use, because the callee's
//! registers start where its arguments do.

use std::rc::Rc;

use hex_vm::abi::align_to;

use super::{
    abi::{Abi, Pass},
    liveness::{self, Positions, Registers},
    repr::{Repr, Reprs},
};
use crate::{
    db::Db,
    mir::{
        Base, Body, Local, Operand, Proj, Rvalue, Stmt,
        escape::{self, Home},
        types,
    },
    sema::ty::TyKind,
};

/// Registers locals may use; the rest are kept for scratch values and
/// calls.
const LOCAL_BUDGET: u8 = 160;

#[derive(Clone, Debug)]
pub enum Slot {
    /// No bytes.
    Zero,
    /// In `repr.width()` registers from `first`.
    Regs { first: u8, repr: Rc<Repr> },
    /// At `sp + offset` on this function's shadow-stack frame.
    Stack { offset: u32 },
    /// In a heap object allocated on entry; register `ptr` holds its
    /// address for the whole function.
    Heap { ptr: u8 },
    /// In memory the caller owns; register `ptr` holds its address for the
    /// whole function.
    Indirect { ptr: u8 },
}

pub struct Frame {
    pub slots: Vec<Slot>,
    pub abi: Abi,
    /// Holds 0 for the whole function.
    pub zero: u8,
    /// Holds the shadow-stack pointer for the whole function.
    pub sp: u8,
    /// The first register free for scratch values.
    pub first_scratch: u8,
    /// Bytes of shadow stack the `Stack` slots take, from `sp` up.
    pub locals_size: u32,
}

impl Frame {
    /// The frame of `body`, or `None` when its stack locals take more than
    /// the 4 GiB a frame's offsets reach.
    pub fn plan(db: &mut Db, reprs: &mut Reprs, body: &Body, abi: Abi) -> Option<Frame> {
        let homes = escape::placement(db, body);
        let indexed = indexed_in_place(db, body);
        let param_regs = abi.param_regs();
        let count = body.locals.len();
        let mut slots: Vec<Option<Slot>> = vec![None; count];
        let mut registers = Registers::new(LOCAL_BUDGET);
        let positions = Positions::new(body);
        let whole = (0, positions.end);

        // Locals that may live in registers, decided by linear scan below.
        let mut tracked = vec![false; count];
        // Registers a local must start in: the argument registers.
        let mut precolored: Vec<Option<u8>> = vec![None; count];
        // Locals needing a register for their address all along.
        let mut pointers: Vec<Local> = Vec::new();

        if abi.ret == Pass::Address {
            slots[0] = Some(Slot::Indirect { ptr: 0 });
            registers.take(0, 1, whole);
        }
        for index in 0..count {
            if slots[index].is_some() {
                continue;
            }
            let local = Local::new(index);
            let repr = reprs.of(db, body.local(local).ty);
            let param = index.checked_sub(1).filter(|&p| p < body.arg_count);
            let home = homes[index];
            let slot = match (repr.as_ref(), param) {
                (Repr::Zero, _) => Some(Slot::Zero),
                (Repr::Memory, Some(p)) => match home {
                    Home::Heap => {
                        pointers.push(local);
                        None
                    }
                    Home::Register | Home::Stack => {
                        registers.take(param_regs[p], 1, whole);
                        Some(Slot::Indirect { ptr: param_regs[p] })
                    }
                },
                (_, _) if home == Home::Heap => {
                    pointers.push(local);
                    None
                }
                (Repr::Memory, None) => Some(Slot::Stack { offset: 0 }),
                (_, _) if (home == Home::Stack) || indexed[index] => Some(Slot::Stack { offset: 0 }),
                (_, param) => {
                    tracked[index] = true;
                    precolored[index] = param.map(|p| param_regs[p]);
                    None
                }
            };
            slots[index] = slot;
        }

        // An argument copied out on entry keeps its incoming registers
        // until the copy is made, before the first statement.
        for (p, &pass) in abi.params.iter().enumerate() {
            let index = p + 1;
            let copied = pointers.contains(&Local::new(index)) || matches!(slots[index], Some(Slot::Stack { .. }));
            if copied {
                let width = match pass {
                    Pass::Regs(width) => width,
                    Pass::Address => 1,
                    Pass::Zero => 0,
                };
                registers.take(param_regs[p], width, (0, 0));
            }
        }

        let ranges = liveness::intervals(body, &positions, &tracked);
        // Arguments first, in the registers they arrive in.
        for index in 0..count {
            if let (Some(reg), Some(range)) = (precolored[index], ranges[index]) {
                let repr = reprs.of(db, body.locals[index].ty);
                registers.take(reg, repr.width(), range);
                slots[index] = Some(Slot::Regs { first: reg, repr });
            }
        }
        // Registers holding a heap local's address, for the whole function.
        for &local in &pointers {
            let ptr = registers
                .find(1, whole)
                .expect("the register budget holds every heap address");
            registers.take(ptr, 1, whole);
            slots[local.index()] = Some(Slot::Heap { ptr });
        }
        // The rest by first position. A local assigned as a copy of
        // another whose life ends at that copy takes the other's registers
        // when they are free for the rest of its life, so the copy costs
        // nothing.
        let copies = copied_from(body, &positions);
        let mut order: Vec<usize> = (0..count)
            .filter(|&index| tracked[index] && slots[index].is_none())
            .collect();
        order.sort_by_key(|&index| ranges[index].map_or(0, |range| range.0));
        for index in order {
            let repr = reprs.of(db, body.locals[index].ty);
            let range = ranges[index].unwrap_or((0, 0));
            let shared = copies[index].and_then(|(from, at)| match &slots[from.index()] {
                Some(Slot::Regs { first, .. })
                    if (body.locals[from.index()].ty == body.locals[index].ty)
                        && (ranges[from.index()].map(|r| r.1) == Some(at))
                        && (range.0 == at)
                        && registers.free(*first, repr.width(), (at + 1, range.1)) =>
                {
                    Some(*first)
                }
                _ => None,
            });
            slots[index] = Some(match shared.or_else(|| registers.find(repr.width(), range)) {
                Some(first) => {
                    registers.take(first, repr.width(), range);
                    Slot::Regs { first, repr }
                }
                None => Slot::Stack { offset: 0 },
            });
        }
        // Arguments arrive in, and results leave from, registers 0 on, so
        // `zero` and `sp` sit above both.
        let top = registers.top().max(abi.narg as u8).max(abi.nret as u8);

        // Shadow-stack offsets.
        let mut locals_size = 0u32;
        let mut slots: Vec<Slot> = slots
            .into_iter()
            .map(|slot| slot.expect("every local is placed"))
            .collect();
        for (index, slot) in slots.iter_mut().enumerate() {
            if let Slot::Stack { offset } = slot {
                let layout = db.layout(body.locals[index].ty);
                let at = align_to(u64::from(locals_size), layout.align.max(8));
                *offset = u32::try_from(at).ok()?;
                locals_size = u32::try_from(at.checked_add(layout.size)?).ok()?;
            }
        }
        let locals_size = u32::try_from(align_to(u64::from(locals_size), 8)).ok()?;

        Some(Frame {
            slots,
            abi,
            zero: top,
            sp: top + 1,
            first_scratch: top + 2,
            locals_size,
        })
    }

    pub fn slot(&self, local: Local) -> &Slot {
        &self.slots[local.index()]
    }
}

/// For each local, whether some place indexes it directly as an array
/// with a value known only at run time.
fn indexed_in_place(db: &mut Db, body: &Body) -> Vec<bool> {
    let mut indexed = vec![false; body.locals.len()];
    for block in &body.blocks {
        for stmt in &block.stmts {
            for place in liveness::stmt_places(stmt) {
                let Base::Local(local) = place.base else { continue };
                let mut ty = body.local(local).ty;
                for &proj in body.projs(*place) {
                    match proj {
                        Proj::Deref => break,
                        Proj::Index(_) if matches!(db.types.kind(ty), TyKind::Array(..)) => {
                            indexed[local.index()] = true;
                            break;
                        }
                        _ => {}
                    }
                    ty = types::project(db, ty, proj).expect("lowered places are valid");
                }
            }
        }
    }
    indexed
}

/// For each local assigned as a whole copy of another local, that other
/// local and the position of the first such copy.
fn copied_from(body: &Body, positions: &Positions) -> Vec<Option<(Local, u32)>> {
    let mut copies = vec![None; body.locals.len()];
    for (b, block) in body.blocks.iter().enumerate() {
        for (i, stmt) in block.stmts.iter().enumerate() {
            let Stmt::Assign(dest, Rvalue::Use(Operand::Copy(src) | Operand::Move(src))) = stmt else {
                continue;
            };
            if let (Some(to), Some(from)) = (dest.as_local(), src.as_local())
                && copies[to.index()].is_none()
            {
                copies[to.index()] = Some((from, positions.start[b] + (i as u32)));
            }
        }
    }
    copies
}
