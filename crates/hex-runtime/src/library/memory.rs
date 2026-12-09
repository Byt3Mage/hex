//! `Memory`: VM memory during one syscall or native call, with typed
//! reading, writing and allocating, and the use of resources, and `Context`,
//! which a syscall's handler gets: the lent state and the memory.
//!
//! Every access is checked: an address out of bounds traps with
//! `MemoryOOB`, and a value read into Rust is checked for its type (see
//! `types`). Writing a value that holds heap addresses applies the write
//! barrier first.
//!
//! An allocation names the values the caller still needs: `keep`, `()` for
//! none, one value, or a tuple of them. A full heap is collected before
//! giving up, keeping the register file, the shadow stack, the kept values
//! and the value being allocated; the collector never moves objects, so
//! every kept address stays valid. A value the function wrote into its own
//! call window is in the register file, so it needs no `keep`.

use core::{
    num::NonZeroU64,
    ops::{Deref, DerefMut},
};

use hex_vm::{Trap, word};

use hex_vm::abi::{Ty, tag};

use super::{
    resource::{self, Owned, Resource, ResourceRef},
    shapes,
};
use crate::{
    HOST_INVALID, HOST_NO_SHAPE, OUT_OF_MEMORY,
    gc::{self, Gc, RES_PAYLOAD},
    types::{
        Bytes, BytesMut, EMPTY_BUFFER, HexList, HexString, HexType, HexValues, Ref, RefMut, Slice, SliceMut, Str,
        Visit, span, span_mut, traced,
    },
};

/// VM memory during one call, and the register file, which with the
/// shadow stack in memory holds every root outside the heap.
pub struct Memory<'c> {
    memory: &'c mut [u8],
    registers: &'c [word],
}

/// What a syscall's handler gets: the embedder's state, lent for the call, and
/// VM memory, which `Context` derefs to.
pub struct Context<'c, S> {
    pub state: &'c mut S,
    pub(crate) memory: Memory<'c>,
}

impl<'c, S> Deref for Context<'c, S> {
    type Target = Memory<'c>;

    fn deref(&self) -> &Memory<'c> {
        &self.memory
    }
}

impl<S> DerefMut for Context<'_, S> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.memory
    }
}

/// Marks every heap address of the values it visits, keeping the first
/// failure.
struct Mark<'g, 'm> {
    gc: &'g mut Gc<'m>,
    result: Result<(), Trap>,
}

impl Visit for Mark<'_, '_> {
    fn visit<T: HexType>(&mut self, value: &T) {
        value.addrs(&mut |addr| {
            if self.result.is_ok() {
                self.result = self.gc.mark_root(addr);
            }
        });
    }
}

/// The bytes of the payload of the resource `r` refers to.
fn payload<P: Resource>(memory: &[u8], r: ResourceRef<P>) -> Result<Bytes<'_>, Trap> {
    let at = r.addr().checked_add(RES_PAYLOAD as u64).ok_or(Trap::MemoryOOB)?;
    span(memory, at, P::FORM.layout.size).map(Bytes::new)
}

impl<'c> Memory<'c> {
    pub(crate) fn new(memory: &'c mut [u8], registers: &'c [word]) -> Self {
        Memory { memory, registers }
    }

    /// The value `r` points at.
    pub fn read<T: HexType>(&self, r: impl Into<Ref<T>>) -> Result<T, Trap> {
        T::read(Bytes::new(span(self.memory, r.into().addr(), T::FORM.layout.size)?))
    }

    /// Stores `value` where `r` points.
    pub fn write<T: HexType>(&mut self, r: RefMut<T>, value: T) -> Result<(), Trap> {
        self.store(r.addr(), &value)
    }

    /// The text `s` refers to.
    pub fn str(&self, s: Str) -> Result<&str, Trap> {
        self.text_at(s.addr(), s.len())
    }

    /// Element `index` of `s`.
    pub fn get<T: HexType>(&self, s: impl Elements<T>, index: u64) -> Result<T, Trap> {
        let (addr, len) = s.span();
        if index >= len {
            return Err(Trap::MemoryOOB);
        }
        let size = T::FORM.layout.size;
        let at = index.checked_mul(size).and_then(|offset| addr.checked_add(offset));
        T::read(Bytes::new(span(self.memory, at.ok_or(Trap::MemoryOOB)?, size)?))
    }

    /// Each element of `s`, in order. The elements' bytes are bounds-checked
    /// once, here; each element is checked for its type as it is read.
    pub fn iter<T: HexType>(&self, s: impl Elements<T>) -> Result<impl Iterator<Item = Result<T, Trap>> + '_, Trap> {
        let (addr, len) = s.span();
        let stride = T::FORM.layout.size;
        let bytes = Bytes::new(span(
            self.memory,
            addr,
            stride.checked_mul(len).ok_or(Trap::MemoryOOB)?,
        )?);
        let stride = stride as usize;
        Ok((0..(len as usize)).map(move |index| bytes.read(index * stride)))
    }

    /// Stores `value` as element `index` of `s`.
    pub fn set<T: HexType>(&mut self, s: SliceMut<T>, index: u64, value: T) -> Result<(), Trap> {
        if index >= s.len() {
            return Err(Trap::MemoryOOB);
        }
        let at = index
            .checked_mul(T::FORM.layout.size)
            .and_then(|offset| s.addr().checked_add(offset));
        self.store(at.ok_or(Trap::MemoryOOB)?, &value)
    }

    /// The text of `s`.
    pub fn text(&self, s: HexString) -> Result<&str, Trap> {
        match s.len {
            0 => Ok(""),
            len => self.text_at(s.buf, len),
        }
    }

    /// A new heap object holding `value`.
    pub fn alloc<T: HexType>(&mut self, value: T, keep: impl HexValues) -> Result<RefMut<T>, Trap> {
        let shape = shapes::find(self.memory, const { tag(T::TY) })?;
        if (shape & shapes::RESOURCE) != 0 {
            return Err(Trap::Host(HOST_NO_SHAPE));
        }
        let obj = self.allocate(&value, &keep, |gc| gc.alloc(T::FORM.layout.size, shape))?;
        value.write(BytesMut::new(span_mut(self.memory, obj.get(), T::FORM.layout.size)?))?;
        Ok(RefMut::from_nonzero(obj))
    }

    /// A new open resource whose payload is `payload` and whose cost, what it holds outside
    /// the heap, is `cost` (spec 12.3). Its library must have registered `P` with
    /// `Binder::resource`.
    pub fn alloc_resource<P: Resource>(
        &mut self,
        payload: P,
        cost: u64,
        keep: impl HexValues,
    ) -> Result<ResourceRef<P>, Trap> {
        let shape = shapes::find(self.memory, const { resource::key::<P>() })?;
        if (shape & shapes::RESOURCE) == 0 {
            return Err(Trap::Host(HOST_NO_SHAPE));
        }
        let shape = shape & !shapes::RESOURCE;
        let size = P::FORM.layout.size;
        let cell = self.allocate(&(), &keep, |gc| gc.alloc_resource(size, shape, cost))?;
        let payload_at = cell.get().checked_add(RES_PAYLOAD as u64).ok_or(Trap::MemoryOOB)?;
        payload.write(BytesMut::new(span_mut(self.memory, payload_at, size)?))?;
        Ok(ResourceRef::from_nonzero(cell))
    }

    /// A copy of the payload of the resource `r` refers to while it is open, or `None` once
    /// it is closed. The copy is for operating on the resource, never for releasing it.
    pub fn resource<P: Resource>(&self, r: ResourceRef<P>) -> Result<Option<P>, Trap> {
        if !gc::resource_open(self.memory, r.addr())? {
            return Ok(None);
        }
        P::read(payload(self.memory, r)?).map(Some)
    }

    /// Closes the resource `r` refers to: the first time, through any reference, its payload,
    /// to release; `None` after that. Its finalizer then never runs.
    pub fn take_resource<P: Resource>(&mut self, r: ResourceRef<P>) -> Result<Option<Owned<P>>, Trap> {
        if !Gc::open(self.memory)?.close_resource(r.addr())? {
            return Ok(None);
        }
        P::read(payload(self.memory, r)?).map(|payload| Some(Owned::new(payload)))
    }

    /// A new `String` holding `text`.
    pub fn new_string(&mut self, text: &str, keep: impl HexValues) -> Result<HexString, Trap> {
        let v: HexList<u8> = self.new_list(text.as_bytes(), keep)?;
        Ok(HexString { buf: v.buf, cap: v.cap, len: v.len })
    }

    /// A new `List(T)` holding `items`.
    pub fn new_list<T: HexType>(&mut self, items: &[T], keep: impl HexValues) -> Result<HexList<T>, Trap> {
        let count = items.len() as u64;
        if count == 0 {
            return Ok(HexList::from_words(EMPTY_BUFFER, 0, 0));
        }
        let shape = shapes::find(self.memory, const { tag(&Ty::Unsized(T::TY)) })?;
        let buf = self.allocate(&Items(items), &keep, |gc| gc.alloc_array(shape, count))?;
        // The elements follow the array's count word.
        let elements = buf.get().checked_add(8).ok_or(Trap::MemoryOOB)?;
        // Values of no bytes have nothing to write.
        let stride = T::FORM.layout.size;
        if stride > 0 {
            let bytes = span_mut(self.memory, elements, stride.checked_mul(count).ok_or(Trap::MemoryOOB)?)?;
            for (item, bytes) in items.iter().zip(bytes.chunks_exact_mut(stride as usize)) {
                item.write(BytesMut::new(bytes))?;
            }
        }
        Ok(HexList::from_words(elements, count, count))
    }

    /// Runs `alloc`; on a full heap, collects once, keeping `value` and
    /// `keep`, and runs it again.
    fn allocate(
        &mut self,
        value: &impl HexValues,
        keep: &impl HexValues,
        alloc: impl Fn(&mut Gc) -> Result<word, Trap>,
    ) -> Result<NonZeroU64, Trap> {
        if let Some(obj) = NonZeroU64::new(alloc(&mut Gc::open(self.memory)?)?) {
            return Ok(obj);
        }
        let mut gc = Gc::open(self.memory)?;
        gc.finish()?;
        gc.begin_cycle()?;
        gc.mark_registers(self.registers)?;
        gc.mark_stack()?;
        let mut mark = Mark { gc: &mut gc, result: Ok(()) };
        value.each(&mut mark);
        keep.each(&mut mark);
        mark.result?;
        gc.finish()?;
        NonZeroU64::new(alloc(&mut gc)?).ok_or(OUT_OF_MEMORY)
    }

    /// Writes `value` at `at`, after the write barrier when it holds heap
    /// addresses.
    fn store<T: HexType>(&mut self, at: u64, value: &T) -> Result<(), Trap> {
        let size = T::FORM.layout.size;
        if const { traced(T::TY) } {
            Gc::open(self.memory)?.barrier_range(at, size)?;
        }
        value.write(BytesMut::new(span_mut(self.memory, at, size)?))
    }

    fn text_at(&self, addr: u64, len: u64) -> Result<&str, Trap> {
        core::str::from_utf8(span(self.memory, addr, len)?).map_err(|_| Trap::Host(HOST_INVALID))
    }

    /// The bytes `s` refers to.
    pub fn bytes(&self, s: impl Into<Slice<u8>>) -> Result<&[u8], Trap> {
        let s = s.into();
        span(self.memory, s.addr(), s.len())
    }

    /// The bytes `s` refers to, to write. Bytes hold no heap address, so writing them needs
    /// no barrier.
    pub fn bytes_mut(&mut self, s: SliceMut<u8>) -> Result<&mut [u8], Trap> {
        span_mut(self.memory, s.addr(), s.len())
    }

    /// The collector, for the runtime's own natives.
    pub(crate) fn gc(&mut self) -> Result<Gc<'_>, Trap> {
        Gc::open(self.memory)
    }

    /// A full collection, with the register file and the shadow stack as its roots, for the
    /// runtime's `gc_collect`.
    pub(crate) fn collect(&mut self) -> Result<(), Trap> {
        let mut gc = Gc::open(self.memory)?;
        gc.finish()?;
        gc.begin_cycle()?;
        gc.mark_registers(self.registers)?;
        gc.mark_stack()?;
        gc.finish()
    }
}

/// The items of a new `List`, kept alive while its buffer is allocated.
struct Items<'a, T>(&'a [T]);

impl<T: HexType> HexValues for Items<'_, T> {
    const TYS: &'static [Ty<'static>] = &[];

    fn each(&self, visit: &mut impl Visit) {
        self.0.iter().for_each(|item| visit.visit(item));
    }
}

/// A run of `T`s in VM memory: a slice, or a `List`'s elements.
pub trait Elements<T> {
    /// The address of the first element, and how many there are.
    fn span(self) -> (u64, u64);
}

impl<T> Elements<T> for Slice<T> {
    fn span(self) -> (u64, u64) {
        (self.addr(), self.len())
    }
}

impl<T> Elements<T> for SliceMut<T> {
    fn span(self) -> (u64, u64) {
        (self.addr(), self.len())
    }
}

/// The elements in use, at the start of the buffer.
impl<T> Elements<T> for HexList<T> {
    fn span(self) -> (u64, u64) {
        (self.buf, self.len)
    }
}

impl<T> From<RefMut<T>> for Ref<T> {
    fn from(r: RefMut<T>) -> Ref<T> {
        r.as_ref()
    }
}

impl<T> From<SliceMut<T>> for Slice<T> {
    fn from(s: SliceMut<T>) -> Slice<T> {
        s.as_slice()
    }
}
