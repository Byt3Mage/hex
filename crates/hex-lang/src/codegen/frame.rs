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
    repr::{Form, Repr, Reprs},
};
use crate::{
    db::Db,
    diagnostics::{Diagnostic, Reported},
    mir::{
        Base, Body, Local, Operand, Place, Proj, Rvalue, Stmt,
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
    /// The first register free for scratch values: 256 when none is.
    pub first_scratch: u32,
    /// Bytes of shadow stack the `Stack` slots take, from `sp` up.
    pub locals_size: u32,
}

/// Why a function has no frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// Its stack locals take more than the 4 GiB a frame's offsets reach.
    TooLarge,
    /// Its arguments, results, heap addresses, `zero` and `sp` take more
    /// than the 256 registers a function has.
    TooManyRegisters,
    /// A local was left unplaced, an internal error kept with the
    /// database.
    Internal(Reported),
}

impl Frame {
    /// The frame of `body`.
    pub fn plan(db: &mut Db, reprs: &mut Reprs, body: &Body, abi: Abi) -> Result<Frame, FrameError> {
        // Both come from the instance's signature: the body's arguments
        // as lowering binds its parameters, and the ABI's from the same
        // parameter types.
        if abi.params.len() != body.arg_count {
            let what = "a body's arguments differ from its signature's";
            return Err(FrameError::Internal(
                db.internal_error(Diagnostic::internal(None, what)),
            ));
        }
        let homes = escape::placement(db, body);
        let indexed = indexed_in_place(db, body);
        let param_regs = abi.param_regs();
        let count = body.locals.len();
        let mut slots: Vec<Option<Slot>> = vec![None; count];
        let mut registers = Registers::default();
        let positions = Positions::new(body);
        let whole = (0, positions.end);

        // Locals that may live in registers, decided by linear scan below:
        // the representation each would be held in.
        let mut held: Vec<Option<Rc<Repr>>> = vec![None; count];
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
            let form = reprs.of(db, body.local(local).ty);
            let param = index.checked_sub(1).filter(|&p| p < body.arg_count);
            let home = homes[index];
            let slot = match (&form, param) {
                (form, _) if form.is_zero() => Some(Slot::Zero),
                (Form::Memory, Some(p)) => match home {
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
                (Form::Memory, None) => Some(Slot::Stack { offset: 0 }),
                (_, _) if (home == Home::Stack) || indexed[index] => Some(Slot::Stack { offset: 0 }),
                (Form::Regs(repr), param) => {
                    held[index] = Some(repr.clone());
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

        let tracked: Vec<bool> = held.iter().map(Option::is_some).collect();
        let ranges = liveness::intervals(body, &positions, &tracked);
        // Arguments first, in the registers they arrive in.
        for index in 0..count {
            if let (Some(reg), Some(range), Some(repr)) = (precolored[index], ranges[index], held[index].clone()) {
                registers.take(reg, repr.width(), range);
                slots[index] = Some(Slot::Regs { first: reg, repr });
            }
        }
        // Registers holding a heap local's address, for the whole function:
        // within the budget when there is room, and anywhere below `zero`
        // and `sp` otherwise.
        for &local in &pointers {
            let ptr = registers
                .find(1, whole, usize::from(LOCAL_BUDGET))
                .or_else(|| registers.find(1, whole, Registers::FILE - 2))
                .ok_or(FrameError::TooManyRegisters)?;
            registers.take(ptr, 1, whole);
            slots[local.index()] = Some(Slot::Heap { ptr });
        }
        // The rest by first position. A local assigned as a copy of
        // another whose life ends at that copy takes the other's registers
        // when they are free for the rest of its life, so the copy costs
        // nothing.
        let copies = copied_from(body, &positions);
        let mut order: Vec<(usize, Rc<Repr>)> = (0..count)
            .filter(|&index| slots[index].is_none())
            .filter_map(|index| Some((index, held[index].clone()?)))
            .collect();
        order.sort_by_key(|&(index, _)| ranges[index].map_or(0, |range| range.0));
        for (index, repr) in order {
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
            let found = shared.or_else(|| registers.find(repr.width(), range, usize::from(LOCAL_BUDGET)));
            slots[index] = Some(match found {
                Some(first) => {
                    registers.take(first, repr.width(), range);
                    Slot::Regs { first, repr }
                }
                None => Slot::Stack { offset: 0 },
            });
        }
        // Arguments arrive in, and results leave from, registers 0 on, so
        // `zero` and `sp` sit above both.
        let top = registers.top().max(usize::from(abi.window()));
        let (Ok(zero), Ok(sp)) = (u8::try_from(top), u8::try_from(top + 1)) else {
            return Err(FrameError::TooManyRegisters);
        };

        // Shadow-stack offsets.
        let mut locals_size = 0u32;
        // Every local is placed above: by its kind in the first loop, and
        // the ones it leaves open, heap locals and locals for linear scan,
        // by the loops over `pointers` and over `tracked`.
        let Some(mut slots) = slots.into_iter().collect::<Option<Vec<Slot>>>() else {
            let what = "frame planning leaves a local unplaced";
            return Err(FrameError::Internal(
                db.internal_error(Diagnostic::internal(None, what)),
            ));
        };
        for (index, slot) in slots.iter_mut().enumerate() {
            if let Slot::Stack { offset } = slot {
                let layout = db.layout(body.locals[index].ty);
                let at = align_to(u64::from(locals_size), layout.align.max(8));
                let end = at.checked_add(layout.size).ok_or(FrameError::TooLarge)?;
                *offset = u32::try_from(at).map_err(|_| FrameError::TooLarge)?;
                locals_size = u32::try_from(end).map_err(|_| FrameError::TooLarge)?;
            }
        }
        let locals_size = u32::try_from(align_to(u64::from(locals_size), 8)).map_err(|_| FrameError::TooLarge)?;

        Ok(Frame {
            slots,
            abi,
            zero,
            sp,
            first_scratch: u32::from(sp) + 1,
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
    let mut places: Vec<&Place> = Vec::new();
    for block in &body.blocks {
        places.clear();
        block.for_each_place(|place| places.push(place));
        for place in &places {
            let Base::Local(local) = place.base else { continue };
            let mut ty = body.local(local).ty;
            for &proj in body.projs(**place) {
                match proj {
                    Proj::Deref => break,
                    Proj::Index(_) if matches!(db.types.kind(ty), TyKind::Array(..)) => {
                        indexed[local.index()] = true;
                        break;
                    }
                    _ => {}
                }
                // A projection that does not apply has been reported by
                // the verifier, which keeps such a body from code
                // generation; nothing past it is indexed.
                let Some(next) = types::project(db, ty, proj) else { break };
                ty = next;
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
