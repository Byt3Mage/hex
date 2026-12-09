//! Pages: the page table, small-object pages, large-object spans, raw spans for the shadow stack,
//! pointer lookup, and sweeping.
//!
//! The heap is a contiguous run of `PAGE_SIZE`-aligned pages. The page table holds one u32
//! per page: the page kind in the low byte, and a count in the upper 24 bits. For the first
//! page of a `LARGE` or `RAW` span the count is the span length; for a `TAIL` page it is the
//! distance back to the span's first page. Any address maps to its page in O(1), and from
//! there to the object containing it, which is what lets roots and fields hold interior
//! pointers.

use hex_vm::{Trap, word};

use super::{
    ADDR_RELEASED, CLOSED, F_AVAIL, F_CURSOR, F_DEBT, F_EPOCH, F_EXT_LIMIT, F_EXT_MIN, F_EXTERNAL, F_HINT, F_PAUSE,
    F_PHASE, F_THRESHOLD, F_USED, Gc, IDLE, MARK, OPEN, RELEASING, RES_COST, RES_LINK, RES_STATE, SWEEP, Stack,
    class::{CLASSES, Class, NUM_CLASSES, PAGE_HEADER, PAGE_SIZE, class_of},
    mem::R,
    shape::FINAL,
};

// Page kinds.
pub(super) const FREE: u32 = 0;
pub(super) const SMALL: u32 = 1;
pub(super) const LARGE: u32 = 2;
pub(super) const RAW: u32 = 3;
pub(super) const TAIL: u32 = 4;

// Small page header.
const P_NEXT: usize = 0; // u32: next page in the class's available list, as index + 1; 0 ends it
const P_CLASS: usize = 4; // u8
const P_EPOCH: usize = 5; // u8: sweep epoch in which the page was last swept or created
const P_FINAL: usize = 6; // u8: nonzero once a resource cell has been allocated in the page
const P_FREE: usize = 8; // u16: first slot of the free list, or NO_SLOT
const P_BUMP: usize = 10; // u16: slots at or above this index have never been handed out
const P_NFREE: usize = 12; // u16: free slots, including those never handed out
const NO_SLOT: u16 = u16::MAX;

// Large span header, at the start of the span. The object follows it.
const L_EPOCH: usize = 0; // u8: as P_EPOCH
const L_MARK: usize = 1; // u8
const L_SHAPE: usize = 2; // u16
const L_FINAL: usize = 4; // u8: nonzero when the object is a resource cell
const L_SIZE: usize = 8; // u64: object size in bytes
const LARGE_HDR: usize = 16;

// Object colors, one byte per object. Between cycles every live object is WHITE.
pub(super) const FREED: u8 = 0;
pub(super) const WHITE: u8 = 1;
pub(super) const GRAY: u8 = 2;
pub(super) const BLACK: u8 = 3;

/// Lower bound for the cycle threshold, so tiny heaps do not collect continuously.
const MIN_THRESHOLD: u64 = 64 * PAGE_SIZE as u64;

/// The object containing some address.
pub(super) struct Obj {
    pub base: usize,
    /// Address of the object's color byte.
    pub mark: usize,
    /// Address of the object's u16 shape id.
    pub shape: usize,
}

#[inline(always)]
const fn avail(class: usize) -> usize {
    F_AVAIL + (8 * class)
}

#[inline(always)]
fn bad<T>() -> R<T> {
    Err(Trap::MemoryOOB)
}

impl Gc<'_> {
    /// The address of page `idx`. An index read from memory may be anything: one past the
    /// last page stands for the end of memory, where every access traps, and adding an
    /// offset within a page to it cannot overflow.
    #[inline(always)]
    pub(super) fn page(&self, idx: usize) -> usize {
        match idx < self.npages {
            // Inside the heap: checked by `Gc::open`.
            true => self.heap + (idx * PAGE_SIZE),
            false => self.m.0.len(),
        }
    }

    #[inline(always)]
    pub(super) fn entry(&self, idx: usize) -> R<u32> {
        if idx >= self.npages {
            return bad();
        }
        // Inside the page table: checked by `Gc::open`.
        self.m.r32(self.table + (4 * idx))
    }

    #[inline(always)]
    fn set_entry(&mut self, idx: usize, entry: u32) -> R<()> {
        if idx >= self.npages {
            return bad();
        }
        self.m.w32(self.table + (4 * idx), entry)
    }

    #[inline(always)]
    fn epoch(&self) -> R<u8> {
        Ok(self.get(F_EPOCH)? as u8)
    }

    /// Objects allocated while marking are black, so the cycle keeps them without tracing
    /// them. Otherwise they are white: any page an allocation can use during a sweep has
    /// already been swept, so the sweeper never sees the new object as unmarked garbage.
    #[inline(always)]
    fn alloc_color(&self) -> R<u8> {
        Ok(if self.get(F_PHASE)? == MARK { BLACK } else { WHITE })
    }

    /// The size class of a small page, as index and layout.
    #[inline(always)]
    fn class(&self, page: usize) -> R<(usize, Class)> {
        let class = self.m.r8(page + P_CLASS)? as usize;
        match CLASSES.get(class) {
            Some(c) => Ok((class, *c)),
            None => bad(),
        }
    }

    /// Layout and handed-out slot count of small page `p`.
    pub(super) fn small_layout(&self, p: usize) -> R<(Class, usize)> {
        let (_, c) = self.class(p)?;
        let bump = (self.m.r16(p + P_BUMP)? as usize).min(c.cap);
        Ok((c, bump))
    }

    /// The object of the large span starting at `h`.
    #[inline(always)]
    pub(super) fn large_obj(&self, h: usize) -> Obj {
        Obj {
            base: h + LARGE_HDR,
            mark: h + L_MARK,
            shape: h + L_SHAPE,
        }
    }

    fn add_used(&mut self, bytes: u64) -> R<()> {
        let used = self.get(F_USED)?.saturating_add(bytes);
        self.set(F_USED, used)
    }

    fn sub_used(&mut self, bytes: u64) -> R<()> {
        let used = self.get(F_USED)?.saturating_sub(bytes);
        self.set(F_USED, used)
    }

    pub(super) fn alloc_small(&mut self, size: usize, shape: u16) -> R<word> {
        let class = class_of(size);
        let c = CLASSES[class];
        let Some(idx) = self.avail_page(class)? else { return Ok(0) };
        let p = self.page(idx);

        let head = self.m.r16(p + P_FREE)?;
        let slot = if head != NO_SLOT {
            // A freed slot holds the next free slot's index in its first two bytes.
            let slot = head as usize;
            if slot >= c.cap {
                return bad();
            }
            let next = self.m.r16(p + c.data_off + (slot * c.size))?;
            self.m.w16(p + P_FREE, next)?;
            slot
        } else {
            let bump = self.m.r16(p + P_BUMP)?;
            if (bump as usize) >= c.cap {
                return bad();
            }
            self.m.w16(p + P_BUMP, bump + 1)?;
            bump as usize
        };

        let Some(nfree) = self.m.r16(p + P_NFREE)?.checked_sub(1) else { return bad() };
        self.m.w16(p + P_NFREE, nfree)?;
        if nfree == 0 {
            // The page is the head of its class's available list; it leaves the list when full.
            let next = self.m.r32(p + P_NEXT)?;
            self.set(avail(class), next as u64)?;
        }

        let color = self.alloc_color()?;
        self.m.w8(p + PAGE_HEADER + slot, color)?;
        self.m.w16(p + c.shapes_off + (2 * slot), shape)?;
        let obj = p + c.data_off + (slot * c.size);
        self.m.fill(obj, c.size, 0)?;
        self.add_used(c.size as u64)?;
        Ok(obj as word)
    }

    /// A page of `class` with a free slot. During a sweep, unswept pages are swept until one
    /// of this class frees up, so memory is reused before the heap grows.
    fn avail_page(&mut self, class: usize) -> R<Option<usize>> {
        loop {
            let head = self.get(avail(class))?;
            if head != 0 {
                return Ok(Some((head - 1) as usize));
            }
            if (self.get(F_PHASE)? != SWEEP) || self.sweep_page()?.is_none() {
                break;
            }
        }

        let Some(idx) = self.alloc_pages(1)? else { return Ok(None) };
        self.set_entry(idx, SMALL)?;
        let p = self.page(idx);
        let epoch = self.epoch()?;
        self.m.w8(p + P_CLASS, class as u8)?;
        self.m.w8(p + P_EPOCH, epoch)?;
        self.m.w8(p + P_FINAL, 0)?;
        self.m.w16(p + P_FREE, NO_SLOT)?;
        self.m.w16(p + P_BUMP, 0)?;
        self.m.w16(p + P_NFREE, CLASSES[class].cap as u16)?;
        self.push_avail(class, idx)?;
        Ok(Some(idx))
    }

    fn push_avail(&mut self, class: usize, idx: usize) -> R<()> {
        let head = self.get(avail(class))?;
        self.m.w32(self.page(idx) + P_NEXT, head as u32)?;
        self.set(avail(class), (idx + 1) as u64)
    }

    pub(super) fn alloc_large(&mut self, size: usize, shape: u16) -> R<word> {
        let n = (size + LARGE_HDR).div_ceil(PAGE_SIZE);
        let Some(idx) = self.alloc_pages(n)? else { return Ok(0) };
        self.set_span(idx, n, LARGE)?;

        let h = self.page(idx);
        let epoch = self.epoch()?;
        let color = self.alloc_color()?;
        self.m.w8(h + L_EPOCH, epoch)?;
        self.m.w8(h + L_MARK, color)?;
        self.m.w16(h + L_SHAPE, shape)?;
        self.m.w8(h + L_FINAL, 0)?;
        self.m.w64(h + L_SIZE, size as u64)?;
        self.m.fill(h + LARGE_HDR, size, 0)?;
        self.add_used((n * PAGE_SIZE) as u64)?;
        Ok((h + LARGE_HDR) as word)
    }

    /// Takes whole pages for the shadow stack and returns its `[lo, hi)`. Stack pages
    /// are not collected; release them with [`Gc::free_stack`].
    pub fn alloc_stack(&mut self, bytes: usize) -> R<Option<Stack>> {
        let n = bytes.div_ceil(PAGE_SIZE).max(1);
        let Some(idx) = self.alloc_pages(n)? else { return Ok(None) };
        self.set_span(idx, n, RAW)?;
        let lo = self.page(idx);
        let hi = lo + (n * PAGE_SIZE);
        Ok(Some(Stack { lo, hi }))
    }

    /// Releases a stack returned by [`Gc::alloc_stack`].
    pub fn free_stack(&mut self, lo: usize) -> R<()> {
        let idx = lo.checked_sub(self.heap).ok_or(Trap::MemoryOOB)? / PAGE_SIZE;
        let entry = self.entry(idx)?;
        if (entry & 0xFF) != RAW {
            return bad();
        }
        self.release(idx, (entry >> 8) as usize)
    }

    /// Finds `n` consecutive free pages, scanning up from the hint.
    fn alloc_pages(&mut self, n: usize) -> R<Option<usize>> {
        let hint = self.get(F_HINT)? as usize;
        let mut first_free = None;
        let mut run = 0;
        for idx in hint..self.npages {
            if (self.entry(idx)? & 0xFF) != FREE {
                run = 0;
                continue;
            }
            first_free.get_or_insert(idx);
            run += 1;
            if run == n {
                let start = (idx + 1) - n;
                // Pages below the lowest free page stay non-free, so the hint stays valid.
                let lowest = if first_free == Some(start) { idx + 1 } else { first_free.unwrap_or(idx + 1) };
                self.set(F_HINT, lowest as u64)?;
                return Ok(Some(start));
            }
        }
        self.set(F_HINT, first_free.unwrap_or(self.npages) as u64)?;
        Ok(None)
    }

    fn set_span(&mut self, idx: usize, n: usize, kind: u32) -> R<()> {
        self.set_entry(idx, kind | ((n as u32) << 8))?;
        for i in 1..n {
            self.set_entry(idx + i, TAIL | ((i as u32) << 8))?;
        }
        Ok(())
    }

    fn release(&mut self, idx: usize, n: usize) -> R<()> {
        for i in idx..(idx + n) {
            self.set_entry(i, FREE)?;
        }
        if (idx as u64) < self.get(F_HINT)? {
            self.set(F_HINT, idx as u64)?;
        }
        Ok(())
    }

    /// The allocated object containing `ptr`, if there is one.
    pub(super) fn locate(&self, ptr: usize) -> R<Option<Obj>> {
        let Some(off) = ptr.checked_sub(self.heap) else { return Ok(None) };
        let idx = off / PAGE_SIZE;
        if idx >= self.npages {
            return Ok(None);
        }
        let entry = self.entry(idx)?;
        match entry & 0xFF {
            SMALL => {
                let p = self.page(idx);
                let (_, c) = self.class(p)?;
                let Some(rel) = (ptr - p).checked_sub(c.data_off) else { return Ok(None) };
                let slot = (((rel as u64) * c.recip) >> 32) as usize;
                if slot >= (self.m.r16(p + P_BUMP)? as usize) {
                    return Ok(None);
                }
                Ok(Some(Obj {
                    base: p + c.data_off + (slot * c.size),
                    mark: p + PAGE_HEADER + slot,
                    shape: p + c.shapes_off + (2 * slot),
                }))
            }
            LARGE | TAIL => {
                let head = if (entry & 0xFF) == TAIL {
                    let Some(head) = idx.checked_sub((entry >> 8) as usize) else { return bad() };
                    if (self.entry(head)? & 0xFF) != LARGE {
                        return Ok(None);
                    }
                    head
                } else {
                    idx
                };
                let obj = self.large_obj(self.page(head));
                let size = self.m.r64(self.page(head) + L_SIZE)? as usize;
                if (ptr < obj.base) || (ptr >= obj.base.saturating_add(size)) {
                    return Ok(None);
                }
                Ok(Some(obj))
            }
            _ => Ok(None),
        }
    }

    /// Marks the page or span holding the resource cell at `obj` as holding one.
    pub(super) fn mark_final(&mut self, obj: usize) -> R<()> {
        let (page, large) = self.page_of(obj)?;
        self.m.w8(page + if large { L_FINAL } else { P_FINAL }, 1)
    }

    /// The first page of the page or span holding the object at `obj`, and whether it is a
    /// large span.
    fn page_of(&self, obj: usize) -> R<(usize, bool)> {
        let idx = obj.checked_sub(self.heap).ok_or(Trap::MemoryOOB)? / PAGE_SIZE;
        if idx >= self.npages {
            return bad();
        }
        let entry = self.entry(idx)?;
        match entry & 0xFF {
            SMALL => Ok((self.page(idx), false)),
            LARGE => Ok((self.page(idx), true)),
            TAIL => {
                let head = idx.checked_sub((entry >> 8) as usize).ok_or(Trap::MemoryOOB)?;
                Ok((self.page(head), true))
            }
            _ => bad(),
        }
    }

    /// The finalizer of the `FINAL`-shaped object at `obj`.
    pub(super) fn finalizer_of(&self, obj: usize) -> R<u32> {
        let o = self.locate(obj)?.ok_or(Trap::MemoryOOB)?;
        let rec = self.shape_record(self.m.r16(o.shape)? as u32)?;
        if self.m.r8(rec)? != FINAL {
            return bad();
        }
        self.m.r32(super::mem::offset(rec, 4)?)
    }

    /// What the sweep does with the dead resource cell at `obj`: whether it keeps it. An open
    /// cell is released, pushed on the release list for its finalizer, and its cost stops
    /// counting; a released one waits there; a closed one is freed.
    fn release_dead(&mut self, obj: usize) -> R<bool> {
        match self.m.r64(obj + RES_STATE)? {
            CLOSED => Ok(false),
            OPEN => {
                let cost = self.m.r64(obj + RES_COST)?;
                self.sub_external(cost)?;
                let head = self.m.r64(ADDR_RELEASED)?;
                self.m.w64(obj + RES_LINK, head)?;
                self.m.w64(obj + RES_STATE, RELEASING)?;
                self.m.w64(ADDR_RELEASED, obj as u64)?;
                Ok(true)
            }
            RELEASING => Ok(true),
            _ => bad(),
        }
    }

    /// Releases each dead resource cell of small page `p` that is open, and blackens every
    /// dead one the sweep keeps, so the sweep whitens it instead of freeing it. Returns the
    /// work done.
    fn release_small(&mut self, p: usize) -> R<u64> {
        let (c, bump) = self.small_layout(p)?;
        for slot in 0..bump {
            let mark = p + PAGE_HEADER + slot;
            if self.m.r8(mark)? != WHITE {
                continue;
            }
            let shape = self.m.r16(p + c.shapes_off + (2 * slot))? as u32;
            if (self.m.r8(self.shape_record(shape)?)? == FINAL)
                && self.release_dead(p + c.data_off + (slot * c.size))?
            {
                self.m.w8(mark, BLACK)?;
            }
        }
        Ok(bump as u64)
    }

    /// Starts the sweep phase. Available lists are rebuilt as pages are swept, so allocation
    /// only ever reuses swept pages.
    pub(super) fn begin_sweep(&mut self) -> R<()> {
        let epoch = (self.get(F_EPOCH)? + 1) & 0xFF;
        self.set(F_EPOCH, epoch)?;
        self.set(F_CURSOR, 0)?;
        self.set(F_PHASE, SWEEP)?;
        self.m.w64(super::ADDR_MARKING, 0)?;
        for class in 0..NUM_CLASSES {
            self.set(avail(class), 0)?;
        }
        Ok(())
    }

    /// Sweeps the next unswept page and returns the work done, or None once the sweep has
    /// finished. Pages created during this sweep already carry the current epoch and
    /// are skipped. Every page is swept once per cycle, so a one-byte epoch never
    /// confuses one cycle with the previous one.
    pub(super) fn sweep_page(&mut self) -> R<Option<u64>> {
        let epoch = self.epoch()?;
        loop {
            let idx = self.get(F_CURSOR)? as usize;
            if idx >= self.npages {
                self.finish_sweep()?;
                return Ok(None);
            }
            self.set(F_CURSOR, (idx + 1) as u64)?;
            let entry = self.entry(idx)?;
            let p = self.page(idx);
            match entry & 0xFF {
                SMALL if self.m.r8(p + P_EPOCH)? != epoch => return self.sweep_small(idx, epoch).map(Some),
                LARGE if self.m.r8(p + L_EPOCH)? != epoch => {
                    return self.sweep_large(idx, (entry >> 8) as usize, epoch).map(Some);
                }
                _ => {}
            }
        }
    }

    /// Frees white slots, whitens survivors, then returns the page to the pool if it is empty
    /// or to its class's available list if it has room.
    fn sweep_small(&mut self, idx: usize, epoch: u8) -> R<u64> {
        let p = self.page(idx);
        // Dead resource cells the sweep keeps leave the white slots first.
        let released = match self.m.r8(p + P_FINAL)? {
            0 => 0,
            _ => self.release_small(p)?,
        };
        let (class, c) = self.class(p)?;
        let page = self.m.slice_mut(p, PAGE_SIZE)?;
        let (meta, data) = page.split_at_mut(c.data_off);

        meta[P_EPOCH] = epoch;
        let bump = (u16::from_le_bytes([meta[P_BUMP], meta[P_BUMP + 1]]) as usize).min(c.cap);
        let mut free = u16::from_le_bytes([meta[P_FREE], meta[P_FREE + 1]]);
        let mut nfree = u16::from_le_bytes([meta[P_NFREE], meta[P_NFREE + 1]]);
        let mut freed = 0;

        for (slot, mark) in meta[PAGE_HEADER..(PAGE_HEADER + bump)].iter_mut().enumerate() {
            match *mark {
                WHITE => {
                    *mark = FREED;
                    let at = slot * c.size;
                    data[at..(at + 2)].copy_from_slice(&free.to_le_bytes());
                    free = slot as u16;
                    nfree = nfree.saturating_add(1);
                    freed += c.size;
                }
                GRAY | BLACK => *mark = WHITE,
                _ => {}
            }
        }
        meta[P_FREE..(P_FREE + 2)].copy_from_slice(&free.to_le_bytes());
        meta[P_NFREE..(P_NFREE + 2)].copy_from_slice(&nfree.to_le_bytes());

        self.sub_used(freed as u64)?;
        if (nfree as usize) >= c.cap {
            self.release(idx, 1)?;
        } else if nfree > 0 {
            self.push_avail(class, idx)?;
        }
        Ok((bump as u64) + 1 + released)
    }

    fn sweep_large(&mut self, idx: usize, n: usize, epoch: u8) -> R<u64> {
        let h = self.page(idx);
        match self.m.r8(h + L_MARK)? {
            // A dead resource cell that is open or released stays.
            WHITE if (self.m.r8(h + L_FINAL)? != 0) && self.release_dead(h + LARGE_HDR)? => {}
            WHITE => {
                self.release(idx, n)?;
                self.sub_used((n * PAGE_SIZE) as u64)?;
                return Ok(1);
            }
            GRAY | BLACK => self.m.w8(h + L_MARK, WHITE)?,
            _ => {}
        }
        self.m.w8(h + L_EPOCH, epoch)?;
        Ok(1)
    }

    /// Ends the cycle and sets the next threshold to `pause` percent of the surviving bytes,
    /// capped at 7/8 of capacity so the next cycle can finish before the heap runs out, and
    /// the next external threshold to `pause` percent of the open cost, at least its minimum.
    fn finish_sweep(&mut self) -> R<()> {
        self.set(F_PHASE, IDLE)?;
        self.set(F_DEBT, 0)?;
        let used = self.get(F_USED)?;
        let capacity = (self.npages * PAGE_SIZE) as u64;
        let pause = self.get(F_PAUSE)?;
        let target = (used / 100).saturating_mul(pause);
        self.set(F_THRESHOLD, target.max(MIN_THRESHOLD).min(capacity - (capacity / 8)))?;
        let external = (self.get(F_EXTERNAL)? / 100).saturating_mul(pause);
        self.set(F_EXT_LIMIT, external.max(self.get(F_EXT_MIN)?))
    }
}
