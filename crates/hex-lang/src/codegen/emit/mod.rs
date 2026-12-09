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
pub mod intrinsic;
pub mod loc;
pub mod moves;
pub mod rvalue;
pub mod term;

use std::rc::Rc;

use hex_runtime::gc;
use hex_vm::{FunctionId, Opcode, add, load, loadi, store, throw};

use self::loc::{Area, At, Loc};
use super::{
    Gen,
    abi::Pass,
    asm::{Asm, Label},
    frame::{Frame, Slot},
    helpers::Helper,
};
use crate::mir::{Body, InstanceId, Local, Stmt, Trap, instance};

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
    temp: u32,
    max_temp: u32,
    blocks: Vec<Label>,
    /// Where each block's code starts.
    exit: Label,
    traps: Vec<(u8, Label)>,
    /// Which locals the body borrows, by index (see `liveness::borrowed`).
    borrowed: Vec<bool>,
    /// Whether the function needs a stack frame even with no temporaries:
    /// a stack local, or code that writes the frame's bytes.
    uses_stack: bool,
    /// How many times each local is read (see `liveness::read_counts`).
    read_counts: Vec<u32>,
    /// Set while the operation of a checked statement triple is written,
    /// so `binary` writes the checked instruction (see `checked`).
    checking: bool,
}

/// Writes instance `instance`'s body as function `id`.
pub fn function(g: &mut Gen, id: FunctionId, instance: InstanceId) {
    let body = g.db.inlined_body(instance);
    let abi = g.abi(instance);
    if body.broken.is_some() {
        // Lowering met an internal error, kept with the database, which
        // stops the compile; the module is discarded, so the body is a
        // placeholder that never runs.
        let start = g.module.instructions.len();
        g.module.instructions.push(hex_vm::unreachable());
        g.define(id, start, 0);
        return;
    }
    if !abi.fits() {
        // Reported when the function was given its id; the module is
        // discarded, so the body is a placeholder that never runs.
        let start = g.module.instructions.len();
        g.module.instructions.push(hex_vm::unreachable());
        g.define(id, start, 0);
        return;
    }
    let Some(frame) = Frame::plan(g.db, &mut g.reprs, &body, abi) else {
        g.frame_too_large(instance);
        // The module is discarded, so the body is a placeholder.
        let start = g.module.instructions.len();
        g.module.instructions.push(hex_vm::unreachable());
        g.define(id, start, 0);
        return;
    };
    let start = g.module.instructions.len();
    let mut asm = Asm::new(start);
    let blocks = (0..body.blocks.len()).map(|_| asm.label()).collect();
    let exit = asm.label();
    let first_scratch = u32::from(frame.first_scratch);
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
        checking: false,
    };
    f.write(id, instance, start);
}

impl FnGen<'_, '_> {
    fn write(mut self, id: FunctionId, instance: InstanceId, start: usize) {
        let body = self.body.clone();
        // Every function starts by setting `zero`, which the entry and the
        // body both read.
        self.asm.op(loadi(self.frame.zero, 0));
        let entry_at = self.asm.at();
        for (index, block) in body.blocks.iter().enumerate() {
            let label = self.blocks[index];
            self.asm.bind(label);
            let mut at = 0;
            while at < block.stmts.len() {
                // A checked operation's three statements are one instruction.
                if self.checked_at(&block.stmts, at) {
                    let Stmt::Assign(place, value) = &block.stmts[at + 2] else {
                        unreachable!("a checked operation ends in its assignment")
                    };
                    self.checking = true;
                    self.assign(place, value);
                    self.release(self.frame.first_scratch.into(), 0);
                    at += 3;
                    continue;
                }
                match &block.stmts[at] {
                    Stmt::Assign(place, value) => self.assign(place, value),
                    Stmt::Check { cond, expected, trap } => self.check(cond, *expected, *trap),
                }
                self.release(self.frame.first_scratch.into(), 0);
                at += 1;
            }
            let next = body.blocks.get(index + 1).map(|_| self.blocks[index + 1]);
            self.terminator(block.terminator(), next);
            self.release(self.frame.first_scratch.into(), 0);
        }

        let frame_size = (self.frame.locals_size + self.max_temp).next_multiple_of(8);
        let needs_frame = self.uses_stack || (self.max_temp > 0);

        // The exit.
        let exit = self.exit;
        self.asm.bind(exit);
        if needs_frame {
            let (zero, sp) = (self.frame.zero, self.frame.sp);
            self.add_const(sp, sp, u64::from(frame_size));
            self.asm.op(store(zero, ADDR_SP, sp));
        }
        self.asm.op(hex_vm::ret());

        // The entry, written after the body and moved before it. Its trap
        // label is taken before the traps are written.
        let overflow = needs_frame.then(|| self.trap_label(Trap::StackOverflow));
        let traps = std::mem::take(&mut self.traps);
        for &(code, label) in &traps {
            self.asm.bind(label);
            let reg = self.frame.zero;
            self.asm.op(loadi(reg, i64::from(code)));
            self.asm.op(throw(reg));
        }

        let heap: Vec<(usize, u8)> = self
            .frame
            .slots
            .iter()
            .enumerate()
            .filter_map(|(index, slot)| match slot {
                Slot::Heap { ptr } => Some((index, *ptr)),
                _ => None,
            })
            .collect();
        let stack_args: Vec<usize> = (1..=self.body.arg_count)
            .filter(|&index| matches!(self.frame.slots[index], Slot::Stack { .. }))
            .collect();
        let entry_from = self.asm.at();
        if let Some(overflow) = overflow {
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
            self.release(self.frame.first_scratch.into(), 0);
        }
        let params = self.frame.abi.param_regs();
        for &index in &stack_args {
            let local = Local::new(index);
            let ty = self.body.local(local).ty;
            let from = Loc::regs(ty, params[index - 1]);
            let to = self.local_loc(local);
            self.move_to(&from, &to);
            self.release(self.frame.first_scratch.into(), 0);
        }
        for &(index, ptr) in &heap {
            let local = Local::new(index);
            let ty = self.body.local(local).ty;
            self.alloc_object(ty, ptr);
            if (1..=self.body.arg_count).contains(&index) {
                let p = index - 1;
                let from = match self.frame.abi.params[p] {
                    Pass::Address => Loc {
                        ty,
                        at: At::Mem { base: params[p], offset: 0, area: Area::Any },
                        meta: None,
                    },
                    _ => Loc::regs(ty, params[p]),
                };
                let to = Loc {
                    ty,
                    at: At::Mem { base: ptr, offset: 0, area: Area::Fresh },
                    meta: None,
                };
                self.move_to(&from, &to);
            }
            self.release(self.frame.first_scratch.into(), 0);
        }
        assert!(self.traps.is_empty(), "the entry raises no trap but `StackOverflow`");
        self.asm.move_to(entry_from, entry_at);
        let entry_pc = start;

        let nreg = self.max_reg;
        let g = self.g;
        g.append(self.asm);
        if nreg > 255 {
            let instance_data = g.db.instances.get(instance);
            let at = g.place_of(&instance_data);
            let name = instance::show(g.db, instance);
            g.too_many_registers(at, name);
            g.define(id, entry_pc, 255);
            return;
        }
        g.define(id, entry_pc, nreg as u8);
    }

    /// A fresh scratch register.
    pub fn reg(&mut self) -> u8 {
        self.regs(1)
    }

    /// `count` fresh scratch registers in a row; the first is returned.
    pub fn regs(&mut self, count: u32) -> u8 {
        let first = self.scratch;
        self.scratch += count;
        self.max_reg = self.max_reg.max(self.scratch);
        // Past 255 the function is reported and discarded; the register
        // number written meanwhile does not matter.
        first.min(255) as u8
    }

    /// Records that a call's callee uses `count` registers from `first`.
    pub fn reach(&mut self, first: u8, count: u32) {
        self.max_reg = self.max_reg.max(u32::from(first) + count);
    }

    /// The next free scratch register, as a mark to release back to.
    pub fn mark(&self) -> (u32, u32) {
        (self.scratch, self.temp)
    }

    /// Gives back every scratch register and temporary byte taken after
    /// `mark`.
    pub fn release(&mut self, scratch: u32, temp: u32) {
        self.scratch = scratch;
        self.temp = temp;
    }

    /// `size` bytes of temporary shadow stack aligned to 8, as a location
    /// of type `ty`.
    pub fn temp(&mut self, ty: crate::sema::ty::TyId) -> Loc {
        let size = self.g.db.layout(ty).size;
        let offset = self.temp;
        self.temp += (size as u32).next_multiple_of(8);
        self.max_temp = self.max_temp.max(self.temp);
        let at = u64::from(self.frame.locals_size + offset);
        Loc {
            ty,
            at: At::Mem { base: self.frame.sp, offset: at, area: Area::Stack },
            meta: None,
        }
    }

    /// The label of the code raising `trap`.
    pub fn trap_label(&mut self, trap: Trap) -> Label {
        let code = trap.code();
        if let Some(&(_, label)) = self.traps.iter().find(|(c, _)| *c == code) {
            return label;
        }
        let label = self.asm.label();
        self.traps.push((code, label));
        label
    }

    /// `dst = src + value`.
    pub fn add_const(&mut self, dst: u8, src: u8, value: u64) {
        self.const_op(Opcode::ADD, dst, src, value);
    }

    /// `dst = src - value`.
    pub fn sub_const(&mut self, dst: u8, src: u8, value: u64) {
        self.const_op(Opcode::SUB, dst, src, value);
    }

    /// `dst = src * value`.
    pub fn mul_const(&mut self, dst: u8, src: u8, value: u64) {
        self.const_op(Opcode::MUL, dst, src, value);
    }

    /// `dst = src op value` for `ADD`, `SUB`, or `MUL`, wrapping: the
    /// one-word immediate form when `value` fits a signed byte, the
    /// constant form otherwise.
    pub fn const_op(&mut self, op: Opcode, dst: u8, src: u8, value: u64) {
        let Ok(byte) = i8::try_from(value as i64) else {
            let konst = match op {
                Opcode::ADD => hex_vm::addk(dst, src, value),
                Opcode::SUB => hex_vm::subk(dst, src, value),
                Opcode::MUL => hex_vm::mulk(dst, src, value),
                other => unreachable!("`{other:?}` has no constant form"),
            };
            return self.asm.ops(&konst);
        };
        let imm = hex_vm::Imm8::from_int(i64::from(byte)).expect("a byte fits");
        let small = match op {
            Opcode::ADD => hex_vm::addi(dst, src, imm),
            Opcode::SUB => hex_vm::subi(dst, src, imm),
            Opcode::MUL => hex_vm::muli(dst, src, imm),
            other => unreachable!("`{other:?}` has no constant form"),
        };
        self.asm.op(small);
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

    pub fn block_label(&self, block: crate::mir::body::BlockId) -> Label {
        self.blocks[block.index()]
    }

    pub fn exit_label(&self) -> Label {
        self.exit
    }

    /// Notes that the function writes its shadow-stack frame.
    pub fn use_stack(&mut self) {
        self.uses_stack = true;
    }
}
