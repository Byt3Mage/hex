//! Garbage collector for hex-vm linear memory.
//!
//! An incremental, non-moving, tri-color mark-and-sweep collector with a
//! snapshot-at-the-beginning (deletion) write barrier, designed for bounded pauses.
//!
//! - **Non-moving.** Objects never move, so interior pointers are plain addresses and host
//!   code may hold raw heap addresses.
//! - **Incremental.** Marking and sweeping run in small steps paid for by allocation, so a
//!   pause is bounded by the step size, not by the heap size. Embedders can also run steps
//!   in idle time with [`Gc::step`].
//! - **Snapshot at the beginning.** Roots are scanned once, when a cycle starts. While
//!   marking, every store of a pointer into the heap first shades the pointer it overwrites,
//!   so everything reachable at the snapshot gets marked. Objects allocated while marking
//!   are born black. Registers and shadow stacks therefore need no barrier and are never
//!   rescanned, and marking ends without a final stop-the-world pass.
//! - **Conservative roots, precise heap.** Any root word that points into an allocated
//!   object keeps that object alive. Inside the heap, pointers are found through
//!   compiler-emitted shapes (see [`shape`]).
//!
//! All collector state lives in linear memory, reached through a control block whose address
//! is stored at [`ADDR_CONTROL`], and so does the shadow stack's extent. A collection needs
//! only memory and the register file, which every host and native call gets, so any of them
//! can collect.
//!
//! # Low memory
//!
//! ```text
//! 0   null; never allocated
//! 8   marking flag (u64): nonzero while a cycle is marking
//! 16  address of the control block
//! 24  shadow-stack pointer
//! 32  shadow-stack limit (lowest usable address)
//! 40  address of the host's shape table (`host::shapes::ADDR_HOST_SHAPES`)
//! 48  shadow-stack base (one past the highest address)
//! 64  first address free for static data and the collector's own layout
//! ```
//!
//! # Compiler contract
//!
//! - Allocate with `gc_alloc(size, shape)` or `gc_alloc_array(shape, count)`. Memory comes
//!   back zeroed. A null result means the heap is full: call the `GC_COLLECT` syscall and
//!   retry once; null again means out of memory.
//! - Before storing a pointer into heap memory, check the marking flag at
//!   address 8 and, if it is nonzero, call `gc_barrier(slot_address)`. Bulk overwrites of
//!   pointer memory call `gc_barrier_range(address, len)` first. Stores to registers and to
//!   the shadow stack need no barrier.
//! - The shadow stack grows down. The word at address 24 is the stack pointer, and live
//!   data is `[sp, base)`, with the base at address 48. It is scanned conservatively at the
//!   start of each cycle.

mod class;
mod heap;
mod mark;
mod mem;
pub mod shape;
#[cfg(test)]
mod tests;

use hex_vm::{Ctx, Flow, NativeFn, Trap, word};

use self::{
    class::{MAX_SMALL, NUM_CLASSES, PAGE_SIZE},
    mem::{Mem, R, addr},
};

use crate::ABORT_OOM;

pub use shape::{ShapeId, ShapeTable, UnionShape};

pub const ADDR_MARKING: usize = 8;
pub const ADDR_CONTROL: usize = 16;
pub const ADDR_SP: usize = 24;
pub const ADDR_STACK_LIMIT: usize = 32;
pub const ADDR_STACK_BASE: usize = 48;

/// Bytes at the bottom of memory reserved for the fixed words above.
pub const RESERVED: usize = 64;

// Control block layout. Every field is a u64.
const F_HEAP: usize = 0; // address of page 0
const F_NPAGES: usize = 8;
const F_TABLE: usize = 16; // page table: one u32 per page
const F_SHAPES: usize = 24; // encoded shape table
const F_GRAY: usize = 32; // gray stack: (object, resume) pairs of u64
const F_GRAY_CAP: usize = 40;
const F_GRAY_LEN: usize = 48;
const F_OVERFLOW: usize = 56; // a gray object did not fit on the gray stack; see Gc::rescan
const F_PHASE: usize = 64;
const F_CURSOR: usize = 72; // next page the sweeper visits
const F_EPOCH: usize = 80; // sweep epoch, bumped when a sweep starts; pages store its low byte
const F_HINT: usize = 88; // no page below this index is free
const F_USED: usize = 96; // bytes held by allocated slots and spans
const F_THRESHOLD: usize = 104; // `used` level at which the next cycle is requested
const F_DEBT: usize = 112; // bytes allocated since the last collector step
const F_REQUEST: usize = 120; // nonzero when a cycle should start; see Gc::take_request
const F_PAUSE: usize = 128;
const F_STEP_MUL: usize = 136;
const F_STEP_SIZE: usize = 144;
const F_AVAIL: usize = 152; // per size class: first page with free slots, as index + 1
const CB_SIZE: usize = F_AVAIL + (8 * NUM_CLASSES);

const IDLE: u64 = 0;
const MARK: u64 = 1;
const SWEEP: u64 = 2;

/// Gray stack entry size: object address and resume index, both u64.
const GRAY_ENTRY: usize = 16;

/// Collector tuning.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Entries in the gray stack. When it overflows, marking falls back to rescanning the heap
    /// for gray objects, which is slower but never loses one.
    pub gray_capacity: usize,
    /// The next cycle starts when the heap reaches this percentage of the bytes that survived
    /// the previous one.
    pub pause: u64,
    /// Collector work done per byte allocated during a cycle, in percent. Each unit of work is
    /// roughly one word traced or one slot swept.
    pub step_mul: u64,
    /// Bytes of allocation between collector steps during a cycle.
    pub step_size: u64,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            gray_capacity: 4096,
            pause: 200,
            step_mul: 200,
            step_size: 8 * 1024,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Idle,
    Mark,
    Sweep,
}

#[derive(Clone, Copy, Debug)]
pub struct Stats {
    pub phase: Phase,
    /// Bytes held by allocated objects, including objects not yet found dead.
    pub used: u64,
    pub threshold: u64,
    /// Bytes of heap pages, including pages of the shadow stack.
    pub capacity: u64,
}

/// The shadow stack, `[lo, hi)`, growing down from `hi`. Both bounds and the stack pointer
/// live in memory, at [`ADDR_STACK_LIMIT`], [`ADDR_STACK_BASE`] and [`ADDR_SP`]; compiled
/// code reads and writes the pointer.
#[derive(Clone, Copy, Debug)]
pub struct Stack {
    pub lo: usize,
    pub hi: usize,
}

/// The collector, operating on the linear memory that holds its state.
pub struct Gc<'a> {
    m: Mem<'a>,
    cb: usize,
    heap: usize,
    npages: usize,
    table: usize,
}

impl<'a> Gc<'a> {
    /// Lays out the collector in `memory` from address `start` up: control block, shape
    /// table, gray stack, page table, then every remaining whole page as heap. Any previous
    /// heap is discarded. Below `start`, only the reserved words are written.
    ///
    /// `start` must be at least [`RESERVED`].
    pub fn init(memory: &'a mut [u8], start: usize, shapes: &[u8], config: &Config) -> R<Self> {
        let len = memory.len();
        let oom = Trap::Abort(ABORT_OOM);
        let mut m = Mem(memory);
        if start < RESERVED {
            return Err(oom);
        }
        m.fill(0, RESERVED, 0)?;

        let mut cursor = start;
        let cb = carve(&mut cursor, len, CB_SIZE, 8).ok_or(oom)?;
        let shape_addr = carve(&mut cursor, len, shapes.len().max(8), 8).ok_or(oom)?;
        let gray_bytes = config.gray_capacity.checked_mul(GRAY_ENTRY).ok_or(oom)?;
        let gray = carve(&mut cursor, len, gray_bytes, 8).ok_or(oom)?;

        // Each page costs PAGE_SIZE bytes plus a 4-byte table entry. Find the largest page count
        // for which the table, the alignment padding and the pages all fit.
        let first = cursor.next_multiple_of(4);
        let mut npages = len.saturating_sub(first) / (PAGE_SIZE + 4);
        while (npages > 0) && (((first + (4 * npages)).next_multiple_of(PAGE_SIZE) + (npages * PAGE_SIZE)) > len) {
            npages -= 1;
        }
        if npages == 0 {
            return Err(oom);
        }
        let table = carve(&mut cursor, len, 4 * npages, 4).ok_or(oom)?;
        let heap = carve(&mut cursor, len, npages * PAGE_SIZE, PAGE_SIZE).ok_or(oom)?;

        m.fill(cb, CB_SIZE, 0)?;
        m.fill(table, 4 * npages, 0)?;
        m.copy_in(shape_addr, shapes)?;

        let capacity = (npages * PAGE_SIZE) as u64;
        let mut gc = Gc { m, cb, heap, npages, table };
        gc.set(F_HEAP, heap as u64)?;
        gc.set(F_NPAGES, npages as u64)?;
        gc.set(F_TABLE, table as u64)?;
        gc.set(F_SHAPES, shape_addr as u64)?;
        gc.set(F_GRAY, gray as u64)?;
        gc.set(F_GRAY_CAP, config.gray_capacity as u64)?;
        gc.set(F_THRESHOLD, capacity / 4)?;
        gc.set(F_PAUSE, config.pause)?;
        gc.set(F_STEP_MUL, config.step_mul)?;
        gc.set(F_STEP_SIZE, config.step_size)?;
        gc.m.w64(ADDR_CONTROL, cb as u64)?;
        Ok(gc)
    }

    /// The collector previously laid out in `memory` by [`Gc::init`].
    pub fn open(memory: &'a mut [u8]) -> R<Self> {
        let m = Mem(memory);
        let cb = addr(m.r64(ADDR_CONTROL)?)?;
        if cb == 0 {
            return Err(Trap::MemoryOOB);
        }
        let heap = addr(m.r64(cb + F_HEAP)?)?;
        let npages = addr(m.r64(cb + F_NPAGES)?)?;
        let table = addr(m.r64(cb + F_TABLE)?)?;
        Ok(Gc { m, cb, heap, npages, table })
    }

    #[inline(always)]
    fn get(&self, field: usize) -> R<u64> {
        self.m.r64(self.cb + field)
    }

    #[inline(always)]
    fn set(&mut self, field: usize, v: u64) -> R<()> {
        self.m.w64(self.cb + field, v)
    }

    /// Allocates `size` zeroed bytes with shape `shape`. Returns null when the heap is full.
    pub fn alloc(&mut self, size: word, shape: word) -> R<word> {
        let shape = u16::try_from(shape).map_err(|_| Trap::MemoryOOB)?;
        let size = match usize::try_from(size) {
            Ok(size) if size <= (self.npages * PAGE_SIZE) => size.max(1),
            _ => return Ok(0),
        };
        self.charge(size as u64)?;
        if size <= MAX_SMALL { self.alloc_small(size, shape) } else { self.alloc_large(size, shape) }
    }

    /// Allocates an `ARRAY`-shaped object of `count` elements and stores `count` in its first
    /// word. Returns null when the heap is full.
    pub fn alloc_array(&mut self, shape: word, count: word) -> R<word> {
        let stride = self.array_stride(shape)?;
        let Some(size) = count.checked_mul(stride).and_then(|b| b.checked_add(8)) else { return Ok(0) };
        let obj = self.alloc(size, shape)?;
        if obj != 0 {
            self.m.w64(addr(obj)?, count)?;
        }
        Ok(obj)
    }

    /// Shades the pointer stored at `slot` if a cycle is marking. Call before overwriting it.
    pub fn barrier(&mut self, slot: word) -> R<()> {
        if self.m.r64(ADDR_MARKING)? != 0 {
            let old = self.m.r64(addr(slot)?)?;
            self.color(old)?;
        }
        Ok(())
    }

    /// [`Gc::barrier`] for every word in `[start, start + len)`.
    pub fn barrier_range(&mut self, start: word, len: word) -> R<()> {
        if self.m.r64(ADDR_MARKING)? != 0 {
            let start = addr(start)?;
            let end = start.checked_add(addr(len)?).ok_or(Trap::MemoryOOB)?;
            self.mark_range(start, end)?;
        }
        Ok(())
    }

    /// Returns true once when allocation has crossed the threshold, meaning the runtime
    /// should call [`Gc::begin_cycle`] and mark its roots.
    pub fn take_request(&mut self) -> R<bool> {
        let request = self.get(F_REQUEST)? != 0;
        if request {
            self.set(F_REQUEST, 0)?;
        }
        Ok(request)
    }

    /// Starts a cycle, finishing any sweep in progress first. Returns false if a cycle is
    /// already marking. On true, the caller must pass every root word to [`Gc::mark_root`]
    /// or [`Gc::mark_range`] before the mutator runs again.
    pub fn begin_cycle(&mut self) -> R<bool> {
        match self.get(F_PHASE)? {
            MARK => return Ok(false),
            SWEEP => self.finish()?,
            _ => {}
        }
        self.set(F_PHASE, MARK)?;
        self.set(F_GRAY_LEN, 0)?;
        self.set(F_OVERFLOW, 0)?;
        self.set(F_DEBT, 0)?;
        self.set(F_REQUEST, 0)?;
        self.m.w64(ADDR_MARKING, 1)?;
        Ok(true)
    }

    /// Treats `w` as a possible pointer and keeps the object it points into alive.
    pub fn mark_root(&mut self, w: word) -> R<()> {
        self.color(w)
    }

    /// [`Gc::mark_root`] for every aligned word in `[start, end)`.
    pub fn mark_range(&mut self, start: usize, end: usize) -> R<()> {
        let mut at = start.next_multiple_of(8);
        while (at + 8) <= end {
            let w = self.m.r64(at)?;
            self.color(w)?;
            at += 8;
        }
        Ok(())
    }

    pub fn mark_registers(&mut self, regs: &[word]) -> R<()> {
        regs.iter().try_for_each(|&w| self.mark_root(w))
    }

    /// Marks the live part of the shadow stack, `[sp, hi)`, all read from memory.
    pub fn mark_stack(&mut self) -> R<()> {
        let stack = self.stack()?;
        let sp = self.stack_pointer()?;
        self.mark_range(sp.clamp(stack.lo, stack.hi), stack.hi)
    }

    /// Runs up to `units` of collector work. Does nothing when no cycle is running.
    pub fn step(&mut self, units: u64) -> R<()> {
        let mut left = units;
        loop {
            match self.get(F_PHASE)? {
                MARK => {
                    left = self.drain(left)?;
                    if left == 0 {
                        return Ok(());
                    }
                }
                SWEEP => {
                    while left > 0 {
                        match self.sweep_page()? {
                            Some(work) => left = left.saturating_sub(work),
                            None => return Ok(()),
                        }
                    }
                    return Ok(());
                }
                _ => return Ok(()),
            }
        }
    }

    /// Completes the running cycle, if any, including its sweep.
    pub fn finish(&mut self) -> R<()> {
        self.step(u64::MAX)
    }

    pub fn stats(&self) -> R<Stats> {
        let phase = match self.get(F_PHASE)? {
            MARK => Phase::Mark,
            SWEEP => Phase::Sweep,
            _ => Phase::Idle,
        };
        Ok(Stats {
            phase,
            used: self.get(F_USED)?,
            threshold: self.get(F_THRESHOLD)?,
            capacity: (self.npages * PAGE_SIZE) as u64,
        })
    }

    /// Makes `stack` the shadow stack, with its pointer at `sp`.
    pub fn set_stack(&mut self, stack: Stack, sp: usize) -> R<()> {
        self.m.w64(ADDR_SP, sp as u64)?;
        self.m.w64(ADDR_STACK_LIMIT, stack.lo as u64)?;
        self.m.w64(ADDR_STACK_BASE, stack.hi as u64)
    }

    /// The shadow stack's extent.
    pub fn stack(&self) -> R<Stack> {
        Ok(Stack {
            lo: addr(self.m.r64(ADDR_STACK_LIMIT)?)?,
            hi: addr(self.m.r64(ADDR_STACK_BASE)?)?,
        })
    }

    /// The shadow-stack pointer as compiled code last left it.
    pub fn stack_pointer(&self) -> R<usize> {
        addr(self.m.r64(ADDR_SP)?)
    }

    /// Adds `bytes` of allocation to the collector's account. When idle, crossing the threshold
    /// raises a request for a new cycle. During a cycle, every `step_size` bytes pays for
    /// `step_mul` percent of that amount in collector work.
    fn charge(&mut self, bytes: u64) -> R<()> {
        if self.get(F_PHASE)? == IDLE {
            if self.get(F_USED)?.saturating_add(bytes) >= self.get(F_THRESHOLD)? {
                self.set(F_REQUEST, 1)?;
            }
            return Ok(());
        }
        let debt = self.get(F_DEBT)?.saturating_add(bytes);
        if debt < self.get(F_STEP_SIZE)? {
            return self.set(F_DEBT, debt);
        }
        self.set(F_DEBT, 0)?;
        let units = (debt / 8).saturating_mul(self.get(F_STEP_MUL)?) / 100;
        self.step(units.max(1))
    }
}

/// Takes `size` bytes aligned to `align` from `*cursor` and moves the cursor past them.
/// `None` when they would end past `len`.
fn carve(cursor: &mut usize, len: usize, size: usize, align: usize) -> Option<usize> {
    let at = cursor.checked_next_multiple_of(align)?;
    let end = at.checked_add(size).filter(|&end| end <= len)?;
    *cursor = end;
    Some(at)
}

/// Native functions the collector provides, under the names modules import them by.
pub const NATIVES: [(&str, NativeFn); 4] = [
    ("gc_alloc", gc_alloc),
    ("gc_alloc_array", gc_alloc_array),
    ("gc_barrier", gc_barrier),
    ("gc_barrier_range", gc_barrier_range),
];

/// `gc_alloc(size, shape) -> ptr`
pub fn gc_alloc(ctx: Ctx) -> Flow {
    native(ctx, |gc, w| {
        let obj = gc.alloc(arg(w, 0)?, arg(w, 1)?)?;
        ret(w, obj)
    })
}

/// `gc_alloc_array(shape, count) -> ptr`
pub fn gc_alloc_array(ctx: Ctx) -> Flow {
    native(ctx, |gc, w| {
        let obj = gc.alloc_array(arg(w, 0)?, arg(w, 1)?)?;
        ret(w, obj)
    })
}

/// `gc_barrier(slot)`
pub fn gc_barrier(ctx: Ctx) -> Flow {
    native(ctx, |gc, w| gc.barrier(arg(w, 0)?))
}

/// `gc_barrier_range(start, len)`
pub fn gc_barrier_range(ctx: Ctx) -> Flow {
    native(ctx, |gc, w| gc.barrier_range(arg(w, 0)?, arg(w, 1)?))
}

/// Runs `f` on the collector and the call's window: its arguments, then its result.
#[inline(always)]
fn native(ctx: Ctx, f: impl FnOnce(&mut Gc, &mut [word]) -> R<()>) -> Flow {
    let (base, len) = (ctx.arg_base(), usize::from(ctx.nargs().max(ctx.nrets())));
    let Ctx { regs, mem, .. } = ctx;
    let window = regs.get_mut(base..(base + len)).ok_or(Trap::Unreachable);
    match window.and_then(|window| Gc::open(mem).and_then(|mut gc| f(&mut gc, window))) {
        Ok(()) => Flow::Continue,
        Err(trap) => Flow::Trap(trap),
    }
}

/// A native's argument. The window is sized by the function's declared signature, so a
/// missing slot means the module declared the native with the wrong arity.
#[inline(always)]
fn arg(window: &[word], i: usize) -> R<word> {
    window.get(i).copied().ok_or(Trap::Unreachable)
}

#[inline(always)]
fn ret(window: &mut [word], v: word) -> R<()> {
    *window.first_mut().ok_or(Trap::Unreachable)? = v;
    Ok(())
}
