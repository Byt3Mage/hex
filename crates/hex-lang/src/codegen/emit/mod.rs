//! One function: its MIR body as hex-vm instructions.
//!
//! The code is laid out as one instruction setting the `zero` register,
//! then the entry, then the body's blocks in order, then the shared exit,
//! then the traps. A function starts at its first instruction, so the
//! entry runs first and falls through into the first block. The entry
//! depends on what the body turned out to need, so it is written last and
//! moved into place; a function that uses no shadow stack and no heap
//! local has an empty one.
//!
//! - entry: claim the shadow-stack frame (`sp -= size`, trapping with
//!   `StackOverflow` below the limit or when the subtraction wraps around),
//!   copy arguments that live on the stack or the heap out of their
//!   registers, and allocate every heap local;
//! - exit: give the frame back and return. A `Return` first moves the
//!   result into registers 0 on, then jumps here, unless it ends the last
//!   block, which falls into it;
//! - traps: one `THROW` per trap code the body raises.
//!
//! Each statement works in scratch registers from `first_scratch` up, and
//! in temporary shadow-stack bytes after the locals; both are given back
//! when the statement ends. A call puts its arguments above every scratch
//! register in use.
//!
//! - `facts`: what the body's types say, for each invariant of a verified
//!   body the code relies on (`Malformed`).
//! - `loc`: places as locations: registers, or memory at an address.
//! - `moves`: moving a value between locations, with write barriers.
//! - `rvalue`: rvalues.
//! - `call`: calls.
//! - `term`: checks and terminators.
//! - `intrinsic`: intrinsics.
//! - `arith`: arithmetic, overflow tests and conversions.
//! - `checked`: an overflow test, its check, and its operation written as
//!   one checked instruction.

pub mod arith;
pub mod call;
pub mod checked;
pub mod facts;
pub mod intrinsic;
pub mod loc;
pub mod moves;
pub mod rvalue;
pub mod term;

use std::rc::Rc;

use hex_runtime::gc;
use hex_vm::{FunctionId, Opcode, add, load, loadi, store, throw};

use self::{
    checked::CheckedOp,
    loc::{Area, Loc, Mem},
};
use super::{
    Gen,
    abi::Pass,
    asm::{Asm, Label, Pending},
    frame::{Frame, FrameError, Slot},
    helpers::Helper,
};
use crate::mir::{Body, InstanceId, Local, Stmt, Trap};

/// Address of the shadow-stack pointer, as a `LOAD`/`STORE` offset from
/// the `zero` register.
pub const ADDR_SP: u8 = gc::ADDR_SP as u8;
/// Address of the shadow-stack limit.
pub const ADDR_STACK_LIMIT: u8 = gc::ADDR_STACK_LIMIT as u8;
/// Address of the word that is nonzero while the collector is marking.
pub const ADDR_MARKING: u8 = gc::ADDR_MARKING as u8;
// The offsets above fit `LOAD`'s and `STORE`'s 8-bit offset field.
const _: () = assert!((gc::ADDR_SP < 256) && (gc::ADDR_STACK_LIMIT < 256) && (gc::ADDR_MARKING < 256));

pub struct FnGen<'g, 'a> {
    pub g: &'g mut Gen<'a>,
    pub body: Rc<Body>,
    pub frame: Frame,
    pub asm: Asm,
    /// The next free scratch register.
    scratch: u32,
    /// One past the highest register used.
    max_reg: u32,
    /// The next free byte of the statement's temporary shadow stack,
    /// counted from the end of the locals.
    temp: u64,
    max_temp: u64,
    blocks: Vec<Label>,
    /// Where each block's code starts.
    exit: Label,
    /// Each trap the code raises: its code, and the label of the code
    /// that throws it, bound once the body is written.
    traps: Vec<(u8, Label, Pending)>,
    /// The instance being written, for its diagnostics.
    instance: InstanceId,
    /// Which locals the body borrows, by index (see `liveness::borrowed`).
    borrowed: Vec<bool>,
    /// Whether the function needs a stack frame even with no temporaries:
    /// a stack local, or code that writes the frame's bytes.
    uses_stack: bool,
    /// How many times each local is read (see `liveness::read_counts`).
    read_counts: Vec<u32>,
    /// Set while the operation of a checked statement triple is written,
    /// so `binary` writes the checked instruction (see `checked`): the
    /// instruction, and whether its integers are signed.
    checking: Option<(CheckedOp, bool)>,
}

/// A body that breaks an invariant code generation relies on, named for
/// the internal error it is reported as. Each invariant is one
/// `mir::verify` checks of every body before it is compiled
/// (`inline::inlined_body`), or one the layout, frame or ABI rules give,
/// and each is documented where it is relied on: meeting one is a compiler
/// bug, and the function it was met in is not written (`FnGen::write`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed(pub &'static str);

/// What writing part of a function gives: `T`, or the invariant the body
/// breaks.
pub type Emit<T = ()> = Result<T, Malformed>;

/// How writing a function's code ended, short of a malformed body.
enum Written {
    Done,
    /// Its frame passes the 4 GiB a frame's offsets reach.
    FrameTooLarge,
}

/// An operation with a constant operand (`FnGen::const_op`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstOp {
    Add,
    Sub,
    Mul,
}

/// Writes instance `instance`'s body as function `id`.
pub fn function(g: &mut Gen, id: FunctionId, instance: InstanceId) {
    let body = g.db.inlined_body(instance);
    write_body(g, id, instance, body);
}

/// Writes `body`, instance `instance`'s inlined body, as function `id`.
pub(crate) fn write_body(g: &mut Gen, id: FunctionId, instance: InstanceId, body: Rc<Body>) {
    // A broken body holds an internal error, kept with the database, and a
    // signature past the call window is reported; either stops the
    // compile, so the module is discarded and the body is a placeholder.
    if body.broken.is_some() {
        return g.placeholder(id);
    }
    let Some(abi) = g.abi(instance) else {
        return g.placeholder(id);
    };
    let frame = match Frame::plan(g.db, &mut g.reprs, &body, abi) {
        Ok(frame) => frame,
        Err(error) => {
            match error {
                FrameError::TooLarge => g.frame_too_large(instance),
                FrameError::TooManyRegisters => g.too_many_registers(instance),
                // Kept with the database already.
                FrameError::Internal(_) => {}
            }
            return g.placeholder(id);
        }
    };
    let start = g.code_end();
    let mut asm = Asm::new(start);
    let (blocks, pending): (Vec<Label>, Vec<Pending>) = (0..body.blocks.len()).map(|_| asm.label()).unzip();
    let (exit, exit_at) = asm.label();
    let first_scratch = frame.first_scratch;
    let uses_stack = frame.locals_size > 0;
    let borrowed = super::liveness::borrowed(&body);
    let read_counts = super::liveness::read_counts(&body);
    let f = FnGen {
        g,
        body,
        frame,
        asm,
        scratch: first_scratch,
        max_reg: first_scratch,
        temp: 0,
        max_temp: 0,
        blocks,
        exit,
        traps: Vec::new(),
        borrowed,
        uses_stack,
        read_counts,
        checking: None,
        instance,
    };
    f.write(id, start, pending, exit_at);
}

impl FnGen<'_, '_> {
    fn write(mut self, id: FunctionId, start: u32, blocks: Vec<Pending>, exit: Pending) {
        match self.code(blocks, exit) {
            Ok(Written::Done) => {}
            Ok(Written::FrameTooLarge) => {
                self.g.frame_too_large(self.instance);
                return self.g.placeholder(id);
            }
            // The body breaks an invariant (`Malformed`): kept as one
            // internal error, which stops the compile, so the module is
            // discarded and the function is a placeholder.
            Err(Malformed(what)) => {
                self.g.internal_error(what);
                return self.g.placeholder(id);
            }
        }
        let nreg = self.max_reg;
        let instance = self.instance;
        let g = self.g;
        g.append(self.asm);
        match u8::try_from(nreg) {
            Ok(nreg) if nreg < u8::MAX => g.define(id, start, nreg),
            // 255 registers at most, so that `zero`, `sp` and every run
            // handed out stay below 256.
            _ => {
                g.too_many_registers(instance);
                g.define(id, start, 0);
            }
        }
    }

    /// The function's code: the body, the exit, the entry and the traps.
    fn code(&mut self, blocks: Vec<Pending>, exit: Pending) -> Emit<Written> {
        let body = self.body.clone();
        // Every function starts by setting `zero`, which the entry and the
        // body both read.
        self.asm.op(loadi(self.frame.zero, 0));
        let entry = self.asm.gap();
        for ((index, block), pending) in body.blocks.iter().enumerate().zip(blocks) {
            self.asm.bind(pending);
            let mut at = 0;
            while at < block.stmts.len() {
                // A checked operation's three statements are one instruction.
                if let Some(checked) = self.checked_at(&block.stmts, at)? {
                    self.checking = Some((checked.op, checked.signed));
                    self.assign(checked.place, checked.value)?;
                    self.release(self.frame.first_scratch, 0);
                    at += 3;
                    continue;
                }
                match &block.stmts[at] {
                    Stmt::Assign(place, value) => self.assign(place, value)?,
                    Stmt::Check { cond, expected, trap } => self.check(cond, *expected, *trap)?,
                }
                self.release(self.frame.first_scratch, 0);
                at += 1;
            }
            let next = self.blocks.get(index + 1).copied();
            self.terminator(block.terminator(), next)?;
            self.release(self.frame.first_scratch, 0);
        }

        // The frame: the locals, then the most temporary bytes any
        // statement takes, within the 4 GiB its offsets reach.
        let Some(frame_size) = self.frame_size() else {
            return Ok(Written::FrameTooLarge);
        };
        let needs_frame = self.uses_stack || (self.max_temp > 0);

        // The exit.
        self.asm.bind(exit);
        if needs_frame {
            let (zero, sp) = (self.frame.zero, self.frame.sp);
            self.add_const(sp, sp, u64::from(frame_size));
            self.asm.op(store(zero, ADDR_SP, sp));
        }
        self.asm.op(hex_vm::ret());

        // The entry, written after the body and moved into the gap before
        // it, since it needs the frame's size.
        let fill = self.asm.begin_fill(entry);
        self.entry(needs_frame, frame_size)?;
        self.asm.end_fill(fill);

        // The code of each trap raised, the entry's included.
        for (code, _, pending) in std::mem::take(&mut self.traps) {
            self.asm.bind(pending);
            let reg = self.frame.zero;
            self.asm.op(loadi(reg, i64::from(code)));
            self.asm.op(throw(reg));
        }
        Ok(Written::Done)
    }

    /// The bytes of shadow stack the function's frame takes, rounded to 8,
    /// or `None` past 4 GiB.
    fn frame_size(&self) -> Option<u32> {
        let size = u64::from(self.frame.locals_size).checked_add(self.max_temp)?;
        u32::try_from(size.checked_next_multiple_of(8)?).ok()
    }

    /// The function's entry: the frame taken off the shadow stack, with
    /// the stack-overflow checks, and the arguments kept on the stack or
    /// the heap copied there.
    fn entry(&mut self, needs_frame: bool, frame_size: u32) -> Emit {
        if needs_frame {
            let overflow = self.trap_label(Trap::StackOverflow);
            let (zero, sp) = (self.frame.zero, self.frame.sp);
            let (old, limit) = (self.reg(), self.reg());
            self.asm.op(load(old, zero, ADDR_SP));
            self.sub_const(sp, old, u64::from(frame_size));
            // A frame larger than the whole stack wraps the subtraction
            // around to a high address, above the old one.
            self.asm.branch(Opcode::JULT, old, sp, overflow);
            self.asm.op(load(limit, zero, ADDR_STACK_LIMIT));
            self.asm.branch(Opcode::JULT, sp, limit, overflow);
            self.asm.op(store(zero, ADDR_SP, sp));
            self.release(self.frame.first_scratch, 0);
        }
        let params = self.frame.abi.param_regs();
        let arg_count = self.body.arg_count;
        // Arguments are locals 1 on, so argument `index` is parameter
        // `index - 1`, whose register `Frame::plan` checked exists.
        for (p, &reg) in params.iter().enumerate().take(arg_count) {
            let local = Local::new(p + 1);
            let (ty, slot) = self.local_slot(local)?;
            match slot {
                Slot::Stack { .. } => {
                    let from = Loc::regs(ty, reg);
                    let to = self.local_loc(local)?;
                    self.move_to(&from, &to)?;
                }
                Slot::Heap { ptr } => {
                    self.alloc_object(ty, ptr);
                    let from = match self.frame.abi.params[p] {
                        Pass::Address => Loc::mem(ty, reg, 0, Area::Any),
                        _ => Loc::regs(ty, reg),
                    };
                    self.move_to(&from, &Loc::mem(ty, ptr, 0, Area::Fresh))?;
                }
                Slot::Zero | Slot::Regs { .. } | Slot::Indirect { .. } => {}
            }
            self.release(self.frame.first_scratch, 0);
        }
        // Every other heap local gets its object.
        let heap: Vec<(Local, u8)> = (arg_count + 1..self.body.locals.len())
            .chain(std::iter::once(0))
            .filter_map(|index| match self.frame.slots.get(index)? {
                Slot::Heap { ptr } => Some((Local::new(index), *ptr)),
                _ => None,
            })
            .collect();
        for (local, ptr) in heap {
            let (ty, _) = self.local_slot(local)?;
            self.alloc_object(ty, ptr);
            self.release(self.frame.first_scratch, 0);
        }
        Ok(())
    }

    /// A fresh scratch register.
    pub fn reg(&mut self) -> u8 {
        self.regs(1)
    }

    /// `count` fresh scratch registers in a row; the first is returned.
    ///
    /// Every run handed out ends at or below register 256, so `first + i`
    /// for `i < count` never passes 255. Past the register file the
    /// function is reported and discarded (`write`), and a run from 0
    /// stands in for the one asked for.
    pub fn regs(&mut self, count: u8) -> u8 {
        let first = self.scratch;
        self.scratch += u32::from(count);
        self.max_reg = self.max_reg.max(self.scratch);
        match u8::try_from(first) {
            Ok(first) if self.scratch <= 256 => first,
            _ => 0,
        }
    }

    /// `count` as a register count: past 255 the function needs more
    /// registers than it has, which is recorded so `write` reports it, and
    /// no registers stand in.
    pub fn count_regs(&mut self, count: usize) -> u8 {
        u8::try_from(count).unwrap_or_else(|_| {
            self.max_reg = u32::MAX;
            0
        })
    }

    /// Records that a call's callee uses `count` registers from `first`.
    pub fn reach(&mut self, first: u8, count: u8) {
        self.max_reg = self.max_reg.max(u32::from(first) + u32::from(count));
    }

    /// The next free scratch register, as a mark to release back to.
    pub fn mark(&self) -> (u32, u64) {
        (self.scratch, self.temp)
    }

    /// Gives back every scratch register and temporary byte taken after
    /// `mark`.
    pub fn release(&mut self, scratch: u32, temp: u64) {
        self.scratch = scratch;
        self.temp = temp;
    }

    /// `size` bytes of temporary shadow stack aligned to 8, as a location
    /// of type `ty`.
    pub fn temp(&mut self, ty: crate::sema::ty::TyId) -> Loc {
        let mem = self.temp_mem(ty);
        Loc::at_mem(ty, mem)
    }

    /// Temporary shadow stack for a value of type `ty`, aligned to 8.
    pub fn temp_mem(&mut self, ty: crate::sema::ty::TyId) -> Mem {
        let size = self.g.db.layout(ty).size;
        let offset = self.temp;
        // Sizes are below 2^63 (`layout::MAX_SIZE`), so the sums saturate
        // only far past the 4 GiB a frame holds, which `frame_size`
        // reports.
        self.temp = offset.saturating_add(size.next_multiple_of(8));
        self.max_temp = self.max_temp.max(self.temp);
        let at = u64::from(self.frame.locals_size).saturating_add(offset);
        Mem { base: self.frame.sp, offset: at, area: Area::Stack }
    }

    /// The label of the code raising `trap`.
    pub fn trap_label(&mut self, trap: Trap) -> Label {
        let code = trap.code();
        if let Some(&(_, label, _)) = self.traps.iter().find(|(c, _, _)| *c == code) {
            return label;
        }
        let (label, pending) = self.asm.label();
        self.traps.push((code, label, pending));
        label
    }

    /// `dst = src + value`.
    pub fn add_const(&mut self, dst: u8, src: u8, value: u64) {
        self.const_op(ConstOp::Add, dst, src, value);
    }

    /// `dst = src - value`.
    pub fn sub_const(&mut self, dst: u8, src: u8, value: u64) {
        self.const_op(ConstOp::Sub, dst, src, value);
    }

    /// `dst = src * value`.
    pub fn mul_const(&mut self, dst: u8, src: u8, value: u64) {
        self.const_op(ConstOp::Mul, dst, src, value);
    }

    /// `dst = src op value`, wrapping: the one-word immediate form when
    /// `value` fits a signed byte, the constant form otherwise.
    pub fn const_op(&mut self, op: ConstOp, dst: u8, src: u8, value: u64) {
        match i8::try_from(value as i64) {
            Ok(byte) => {
                let imm = hex_vm::Imm8::from_i8(byte);
                self.asm.op(match op {
                    ConstOp::Add => hex_vm::addi(dst, src, imm),
                    ConstOp::Sub => hex_vm::subi(dst, src, imm),
                    ConstOp::Mul => hex_vm::muli(dst, src, imm),
                });
            }
            Err(_) => self.asm.ops(&match op {
                ConstOp::Add => hex_vm::addk(dst, src, value),
                ConstOp::Sub => hex_vm::subk(dst, src, value),
                ConstOp::Mul => hex_vm::mulk(dst, src, value),
            }),
        }
    }

    /// `dst = a + b` on addresses.
    pub fn add_regs(&mut self, dst: u8, a: u8, b: u8) {
        self.asm.op(add(dst, a, b));
    }

    /// Allocates a heap object for one value of `ty` and leaves its address
    /// in `dst`.
    pub fn alloc_object(&mut self, ty: crate::sema::ty::TyId, dst: u8) {
        let size = self.g.db.layout(ty).size;
        let shape = self.g.shape(ty, false);
        let helper = self.g.helper(Helper::Alloc);
        let window = self.regs(2);
        self.asm.konst(window, size);
        self.asm.shape(window + 1, shape);
        self.asm.op(hex_vm::call(window, u32::from(helper)));
        self.reach(window, 2);
        self.asm.op(hex_vm::copy(dst, window));
    }

    /// Jumps to `target` unless it is `next`.
    pub fn goto(&mut self, target: Label, next: Option<Label>) {
        if Some(target) != next {
            self.asm.jmp(target);
        }
    }

    /// The label of `block`: every block jumped to exists (`mir::verify`).
    pub fn block_label(&self, block: crate::mir::body::BlockId) -> Emit<Label> {
        self.blocks
            .get(block.index())
            .copied()
            .ok_or(Malformed("a block jumps to a block that does not exist"))
    }

    pub fn exit_label(&self) -> Label {
        self.exit
    }

    /// Notes that the function writes its shadow-stack frame.
    pub fn use_stack(&mut self) {
        self.uses_stack = true;
    }
}
