//! Marking: shading, the gray stack, and shape-driven tracing.
//!
//! An object is white until something shades it gray and pushes it on the gray stack, and
//! black once it has been popped and its pointers shaded. When the gray stack is full, the
//! object stays gray and an overflow flag is set. Once the stack drains, `rescan` walks the
//! heap and pushes every gray object, so a bounded stack never loses work.
//!
//! Large arrays are traced in chunks of `ARRAY_CHUNK` elements. The rest is pushed back as
//! a continuation, so a single huge array cannot overrun a step's budget.

use hex_vm::{Trap, word};

use super::{
    F_GRAY_LEN, F_OVERFLOW, F_SHAPES, GRAY_ENTRY, Gc,
    class::PAGE_HEADER,
    heap::{BLACK, GRAY, LARGE, SMALL, WHITE},
    mem::{R, addr, offset},
    shape::{ARRAY, FINAL, LEAF, STRUCT},
};

const ARRAY_CHUNK: u64 = 256;

impl Gc<'_> {
    /// Grays the object containing `ptr`, if `ptr` points into an allocated white object.
    #[inline]
    pub(super) fn color(&mut self, ptr: word) -> R<()> {
        let Ok(ptr) = usize::try_from(ptr) else { return Ok(()) };
        let Some(obj) = self.locate(ptr)? else { return Ok(()) };
        if self.m.r8(obj.mark)? == WHITE {
            self.m.w8(obj.mark, GRAY)?;
            self.push(obj.base, 0)?;
        }
        Ok(())
    }

    /// Pushes a gray entry. A `resume` of 0 means the object has not been scanned yet;
    /// otherwise it is the array element to continue from. Returns false and sets the
    /// overflow flag when the stack is full.
    fn push(&mut self, obj: usize, resume: u64) -> R<bool> {
        let len = self.gray_len()?;
        if len >= self.gray_cap {
            self.set(F_OVERFLOW, 1)?;
            return Ok(false);
        }
        // Below the capacity `Gc::open` checked lies inside memory.
        let entry = self.gray + (len * GRAY_ENTRY);
        self.m.w64(entry, obj as u64)?;
        self.m.w64(entry + 8, resume)?;
        self.set(F_GRAY_LEN, (len + 1) as u64)?;
        Ok(true)
    }

    /// The entries on the gray stack: at most its capacity, or a trap when
    /// memory holds more, which only a write the collector did not make
    /// leaves there.
    fn gray_len(&self) -> R<usize> {
        match usize::try_from(self.get(F_GRAY_LEN)?) {
            Ok(len) if len <= self.gray_cap => Ok(len),
            _ => Err(Trap::MemoryOOB),
        }
    }

    /// Traces gray objects until `budget` units are spent or marking completes, in which case
    /// the sweep begins. Returns the unspent budget.
    ///
    /// Marking ends, even on memory unsafe code changed: the gray stack holds at most its
    /// capacity (`gray_len`), so each round pops finitely many entries, and a round that
    /// overflowed rescans the heap, whose gray objects the stack has room for one of at least
    /// (`Gc::open`). Scanning an object blackens it, so every rescan blackens one object at
    /// least, of the heap's finitely many.
    pub(super) fn drain(&mut self, budget: u64) -> R<u64> {
        let mut left = budget;
        while left > 0 {
            let len = self.gray_len()?;
            if len == 0 {
                if self.get(F_OVERFLOW)? == 0 {
                    self.begin_sweep()?;
                    return Ok(left);
                }
                self.set(F_OVERFLOW, 0)?;
                left = left.saturating_sub(self.rescan()?);
                continue;
            }
            let entry = self.gray + ((len - 1) * GRAY_ENTRY);
            let obj = addr(self.m.r64(entry)?)?;
            let resume = self.m.r64(entry + 8)?;
            self.set(F_GRAY_LEN, (len - 1) as u64)?;
            left = left.saturating_sub(self.scan(obj, resume)?);
        }
        Ok(0)
    }

    /// Pushes every gray object in the heap. Runs only when the gray stack is empty, so no
    /// object is pushed twice. If the stack fills again, the overflow flag is set and another
    /// rescan follows.
    fn rescan(&mut self) -> R<u64> {
        for idx in 0..self.npages {
            let p = self.page(idx);
            match self.entry(idx)? & 0xFF {
                SMALL => {
                    let (c, bump) = self.small_layout(p)?;
                    for slot in 0..bump {
                        if (self.m.r8(p + PAGE_HEADER + slot)? == GRAY)
                            && !self.push(p + c.data_off + (slot * c.size), 0)?
                        {
                            return Ok((idx as u64) + 1);
                        }
                    }
                }
                LARGE => {
                    let obj = self.large_obj(p);
                    if (self.m.r8(obj.mark)? == GRAY) && !self.push(obj.base, 0)? {
                        return Ok((idx as u64) + 1);
                    }
                }
                _ => {}
            }
        }
        Ok(self.npages as u64)
    }

    /// Blackens a popped object and shades its pointers.
    fn scan(&mut self, obj: usize, resume: u64) -> R<u64> {
        let Some(o) = self.locate(obj)? else { return Ok(1) };
        if resume == 0 {
            self.m.w8(o.mark, BLACK)?;
        }
        let shape = self.m.r16(o.shape)? as u32;
        self.trace(o.base, shape, resume)
    }

    /// Shades every pointer of the value at `at` described by `shape`. Returns the work done.
    fn trace(&mut self, at: usize, shape: u32, resume: u64) -> R<u64> {
        let rec = self.shape_record(shape)?;
        match self.m.r8(rec)? {
            LEAF | FINAL => Ok(1),
            STRUCT => self.trace_struct(at, rec),
            ARRAY => self.trace_array(at, rec, resume),
            _ => Err(Trap::MemoryOOB),
        }
    }

    fn trace_struct(&mut self, at: usize, rec: usize) -> R<u64> {
        let npointers = self.m.r32(offset(rec, 4)?)? as usize;
        let nunions = self.m.r32(offset(rec, 8)?)?;
        let narrays = self.m.r32(offset(rec, 12)?)?;

        let mut p = offset(rec, 16)?;
        for _ in 0..npointers {
            let field = self.m.r32(p)? as usize;
            let v = self.m.r64(offset(at, field)?)?;
            self.color(v)?;
            p = offset(p, 4)?;
        }

        let mut work = (npointers as u64) + 1;
        let mut u = p;
        for _ in 0..nunions {
            let tag_off = self.m.r32(u)? as usize;
            let payload_off = self.m.r32(offset(u, 4)?)? as usize;
            let nvariants = self.m.r32(offset(u, 8)?)? as usize;
            let tag = self.m.r32(offset(at, tag_off)?)? as usize;
            let variants = offset(u, 12)?;
            if tag < nvariants {
                let variant = self.m.r32(offset(variants, 4 * tag)?)?;
                work += self.trace(offset(at, payload_off)?, variant, 0)?;
            }
            u = offset(variants, nvariants.checked_mul(4).ok_or(Trap::MemoryOOB)?)?;
        }

        // An inline array is traced whole: its size is fixed by its type, as a struct's is.
        let mut a = u;
        for _ in 0..narrays {
            let start = offset(at, self.m.r32(a)? as usize)?;
            let count = self.m.r32(offset(a, 4)?)? as usize;
            let stride = self.m.r32(offset(a, 8)?)? as usize;
            let elem = self.m.r32(offset(a, 12)?)?;
            if self.m.r8(self.shape_record(elem)?)? != LEAF {
                for i in 0..count {
                    let element = i.checked_mul(stride).ok_or(Trap::MemoryOOB)?;
                    work += self.trace(offset(start, element)?, elem, 0)?;
                }
            }
            a = offset(a, 16)?;
        }
        Ok(work)
    }

    /// Traces up to `ARRAY_CHUNK` elements from `resume`, then pushes a continuation for the
    /// rest. If the continuation does not fit, the array is grayed again so a rescan restarts
    /// it; rescanning an array is redundant but never wrong.
    fn trace_array(&mut self, at: usize, rec: usize, resume: u64) -> R<u64> {
        let elem = self.m.r32(offset(rec, 4)?)?;
        let stride = self.m.r32(offset(rec, 8)?)? as usize;
        if self.m.r8(self.shape_record(elem)?)? == LEAF {
            return Ok(1);
        }

        let count = self.m.r64(at)?;
        let end = count.min(resume.saturating_add(ARRAY_CHUNK));
        let mut work = 1;
        for i in resume..end {
            let element = (i as usize).checked_mul(stride).ok_or(Trap::MemoryOOB)?;
            work += self.trace(offset(offset(at, 8)?, element)?, elem, 0)?;
        }
        if (end < count)
            && !self.push(at, end)?
            && let Some(obj) = self.locate(at)?
        {
            self.m.w8(obj.mark, GRAY)?;
        }
        Ok(work)
    }

    /// Address of shape `id`'s record.
    pub(super) fn shape_record(&self, id: u32) -> R<usize> {
        let table = addr(self.get(F_SHAPES)?)?;
        if id >= self.m.r32(table)? {
            return Err(Trap::MemoryOOB);
        }
        let entry = offset(offset(table, 8)?, 4 * (id as usize))?;
        offset(table, self.m.r32(entry)? as usize)
    }

    /// Element stride of `ARRAY` shape `shape`.
    pub(super) fn array_stride(&self, shape: word) -> R<word> {
        let id = u32::try_from(shape).map_err(|_| Trap::MemoryOOB)?;
        let rec = self.shape_record(id)?;
        if self.m.r8(rec)? != ARRAY {
            return Err(Trap::MemoryOOB);
        }
        Ok(self.m.r32(offset(rec, 8)?)? as word)
    }
}
