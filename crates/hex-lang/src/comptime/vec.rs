//! `Vec`, `String` and `str` at compile time.
//!
//! A `Vec(T)` is three words, `{ buf, len, cap }`. `buf` is 0 until the
//! vector first needs room, then the address of a heap array object: a
//! count word holding the capacity, then the elements. A `String` is a
//! `Vec(u8)` that always holds valid UTF-8, and a `&str` is the address of
//! its bytes and their count.
//!
//! The rules every back end follows too:
//!
//! - an index or count out of range traps with code 3: `insert(i)` with
//!   `i > len`, `remove(i)` and `swap_remove(i)` with `i >= len`, and any
//!   negative index, count or capacity;
//! - `truncate(n)` does nothing when `n >= len`; `String::truncate` also
//!   traps with code 4 when `n` is not on a character boundary;
//! - when an operation needs room, the new capacity is the largest of
//!   twice the old one, the length needed, and 4. `with_capacity(n)`
//!   allocates exactly `n`; `reserve(n)` makes room for `len + n` by the
//!   same rule; `shrink_to_fit` makes the capacity the length, dropping the
//!   buffer when the vector is empty;
//! - `str` values compare by their bytes, in lexicographic order.

use super::{
    Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    memory::{Address, ObjectKind, ObjectTy, word},
    tables::intrinsics::Call,
};
use crate::{
    mir::{tables::traps::Trap, types},
    sema::{
        items,
        ty::{Prim, TyId, TyKind},
    },
};

/// The smallest capacity a buffer grows to.
const MIN_CAPACITY: u64 = 4;

// -------------------------------------------------------------------------
// The three words

impl Machine<'_> {
    fn buf(&self, v: Address) -> Address {
        Address(self.memory.read_word(v, 8))
    }

    fn len(&self, v: Address) -> u64 {
        self.memory.read_word(v.plus(8), 8)
    }

    fn cap(&self, v: Address) -> u64 {
        self.memory.read_word(v.plus(16), 8)
    }

    fn set_len(&mut self, v: Address, len: u64) {
        self.memory.write_word(v.plus(8), 8, len);
    }

    /// The address of element `index` of the vector at `v`.
    fn element(&self, v: Address, index: u64, stride: u64) -> Address {
        self.buf(v).plus(8 + (index * stride))
    }

    /// Gives the vector at `v`, whose elements are of type `elem`, a new
    /// buffer of exactly `cap` elements, holding its current elements.
    fn rebuffer(&mut self, v: Address, cap: u64, elem: TyId) {
        let stride = self.size(elem);
        let len = self.len(v);
        let buf = match cap {
            0 => Address::NULL,
            _ => {
                let ty = ObjectTy::Elements { elem, header: true };
                let object = self.memory.alloc(8 + (cap * stride), ObjectKind::Heap, ty);
                let buf = Address::new(object, 0);
                self.memory.write_word(buf, 8, cap);
                if len > 0 {
                    let old = self.memory.read(self.element(v, 0, stride), len * stride).to_vec();
                    self.memory.write(buf.plus(8), &old);
                }
                buf
            }
        };
        self.memory.write_word(v, 8, buf.0);
        self.memory.write_word(v.plus(16), 8, cap);
    }

    /// Makes room for `needed` elements, growing by the rule above.
    fn grow(&mut self, v: Address, needed: u64, elem: TyId) {
        let cap = self.cap(v);
        if needed > cap {
            let new = (cap * 2).max(needed).max(MIN_CAPACITY);
            self.rebuffer(v, new, elem);
        }
    }

    /// Appends `count` elements, whose bytes are `bytes`. The count is
    /// given, not worked out, because elements may have no bytes.
    fn push_bytes(&mut self, v: Address, bytes: &[u8], count: u64, elem: TyId) {
        let len = self.len(v);
        self.grow(v, len + count, elem);
        let stride = self.size(elem);
        let at = self.element(v, len, stride);
        self.memory.write(at, bytes);
        self.set_len(v, len + count);
    }

    /// The `len` bytes at `addr`, for a slice or `str` that may be empty.
    fn bytes_at(&self, addr: Address, len: u64) -> Vec<u8> {
        self.memory.read(addr, len).to_vec()
    }

    fn out_of_bounds<T>(&self) -> Result<T, ComptimeError> {
        self.fail(ComptimeErrorKind::Trap(Trap::OutOfBounds))
    }
}

/// The address argument `index` holds.
fn addr(call: &Call, index: usize) -> Address {
    Address(word(&call.args[index][..8]))
}

/// The `int` argument `index` holds.
fn int(call: &Call, index: usize) -> i64 {
    word(&call.args[index]) as i64
}

/// The element type of the vector, or the `u8` of the string, that
/// argument 0 points at.
fn elem(machine: &mut Machine, call: &Call) -> TyId {
    let TyKind::Ref { to, .. } = machine.db.types.kind(call.tys[0]).clone() else {
        unreachable!("a vector is passed by reference")
    };
    element_of(machine, to)
}

/// The element type of a `Vec(T)`, or `u8` for a `String`.
fn element_of(machine: &mut Machine, ty: TyId) -> TyId {
    types::element(machine.db, ty).unwrap_or_else(|| machine.db.types.prim(Prim::U8))
}

/// A scratch object holding three words, for building a vector value.
fn scratch(machine: &mut Machine) -> Address {
    Address::new(machine.memory.alloc(24, ObjectKind::Local, ObjectTy::Bytes), 0)
}

/// A vector value with a new buffer of `cap` elements and none in use.
fn with_buffer(machine: &mut Machine, cap: u64, elem: TyId) -> Vec<u8> {
    let v = scratch(machine);
    machine.rebuffer(v, cap, elem);
    machine.memory.read(v, 24).to_vec()
}

/// A string or `Vec(u8)` value holding exactly `bytes`.
fn holding(machine: &mut Machine, bytes: &[u8]) -> Vec<u8> {
    let byte = machine.db.types.prim(Prim::U8);
    let v = scratch(machine);
    machine.rebuffer(v, bytes.len() as u64, byte);
    machine.push_bytes(v, bytes, bytes.len() as u64, byte);
    machine.memory.read(v, 24).to_vec()
}

fn word_bytes(value: u64) -> Vec<u8> {
    value.to_le_bytes().to_vec()
}

type Out = Result<Vec<u8>, ComptimeError>;

// -------------------------------------------------------------------------
// Vec(T)

pub(super) fn vec_new(_: &mut Machine, _: Call) -> Out {
    Ok(vec![0; 24])
}

pub(super) fn vec_with_capacity(machine: &mut Machine, call: Call) -> Out {
    let n = int(&call, 0);
    if n < 0 {
        return machine.out_of_bounds();
    }
    let elem = element_of(machine, call.ret);
    Ok(with_buffer(machine, n as u64, elem))
}

pub(super) fn vec_len(machine: &mut Machine, call: Call) -> Out {
    Ok(word_bytes(machine.len(addr(&call, 0))))
}

pub(super) fn vec_capacity(machine: &mut Machine, call: Call) -> Out {
    Ok(word_bytes(machine.cap(addr(&call, 0))))
}

pub(super) fn vec_is_empty(machine: &mut Machine, call: Call) -> Out {
    Ok(vec![u8::from(machine.len(addr(&call, 0)) == 0)])
}

pub(super) fn vec_push(machine: &mut Machine, call: Call) -> Out {
    let elem = elem(machine, &call);
    machine.push_bytes(addr(&call, 0), &call.args[1], 1, elem);
    Ok(Vec::new())
}

pub(super) fn vec_pop(machine: &mut Machine, call: Call) -> Out {
    let (v, elem) = (addr(&call, 0), elem(machine, &call));
    let stride = machine.size(elem);
    let len = machine.len(v);
    if len == 0 {
        return Ok(machine.optional(call.ret, None));
    }
    let value = machine
        .memory
        .read(machine.element(v, len - 1, stride), stride)
        .to_vec();
    machine.set_len(v, len - 1);
    Ok(machine.optional(call.ret, Some(&value)))
}

pub(super) fn vec_insert(machine: &mut Machine, call: Call) -> Out {
    let (v, elem, i) = (addr(&call, 0), elem(machine, &call), int(&call, 1));
    let stride = machine.size(elem);
    let len = machine.len(v);
    if (i < 0) || ((i as u64) > len) {
        return machine.out_of_bounds();
    }
    let i = i as u64;
    machine.grow(v, len + 1, elem);
    let after = machine
        .memory
        .read(machine.element(v, i, stride), (len - i) * stride)
        .to_vec();
    machine.memory.write(machine.element(v, i + 1, stride), &after);
    machine.memory.write(machine.element(v, i, stride), &call.args[2]);
    machine.set_len(v, len + 1);
    Ok(Vec::new())
}

pub(super) fn vec_remove(machine: &mut Machine, call: Call) -> Out {
    let (v, elem, i) = (addr(&call, 0), elem(machine, &call), int(&call, 1));
    let stride = machine.size(elem);
    let len = machine.len(v);
    if (i < 0) || ((i as u64) >= len) {
        return machine.out_of_bounds();
    }
    let i = i as u64;
    let value = machine.memory.read(machine.element(v, i, stride), stride).to_vec();
    let after = machine
        .memory
        .read(machine.element(v, i + 1, stride), (len - i - 1) * stride)
        .to_vec();
    machine.memory.write(machine.element(v, i, stride), &after);
    machine.set_len(v, len - 1);
    Ok(value)
}

pub(super) fn vec_swap_remove(machine: &mut Machine, call: Call) -> Out {
    let (v, elem, i) = (addr(&call, 0), elem(machine, &call), int(&call, 1));
    let stride = machine.size(elem);
    let len = machine.len(v);
    if (i < 0) || ((i as u64) >= len) {
        return machine.out_of_bounds();
    }
    let i = i as u64;
    let value = machine.memory.read(machine.element(v, i, stride), stride).to_vec();
    let last = machine
        .memory
        .read(machine.element(v, len - 1, stride), stride)
        .to_vec();
    machine.memory.write(machine.element(v, i, stride), &last);
    machine.set_len(v, len - 1);
    Ok(value)
}

pub(super) fn vec_truncate(machine: &mut Machine, call: Call) -> Out {
    let (v, n) = (addr(&call, 0), int(&call, 1));
    if n < 0 {
        return machine.out_of_bounds();
    }
    if (n as u64) < machine.len(v) {
        machine.set_len(v, n as u64);
    }
    Ok(Vec::new())
}

pub(super) fn vec_clear(machine: &mut Machine, call: Call) -> Out {
    machine.set_len(addr(&call, 0), 0);
    Ok(Vec::new())
}

pub(super) fn vec_append(machine: &mut Machine, call: Call) -> Out {
    let (v, other, elem) = (addr(&call, 0), addr(&call, 1), elem(machine, &call));
    let stride = machine.size(elem);
    let count = machine.len(other);
    if count > 0 {
        let bytes = machine
            .memory
            .read(machine.element(other, 0, stride), count * stride)
            .to_vec();
        machine.push_bytes(v, &bytes, count, elem);
    }
    machine.set_len(other, 0);
    Ok(Vec::new())
}

pub(super) fn vec_extend(machine: &mut Machine, call: Call) -> Out {
    let (v, elem) = (addr(&call, 0), elem(machine, &call));
    let stride = machine.size(elem);
    let other = scratch(machine);
    machine.memory.write(other, &call.args[1]);
    let count = machine.len(other);
    if count > 0 {
        let bytes = machine
            .memory
            .read(machine.element(other, 0, stride), count * stride)
            .to_vec();
        machine.push_bytes(v, &bytes, count, elem);
    }
    Ok(Vec::new())
}

pub(super) fn vec_reserve(machine: &mut Machine, call: Call) -> Out {
    let (v, elem, n) = (addr(&call, 0), elem(machine, &call), int(&call, 1));
    if n < 0 {
        return machine.out_of_bounds();
    }
    let len = machine.len(v);
    machine.grow(v, len + (n as u64), elem);
    Ok(Vec::new())
}

pub(super) fn vec_shrink_to_fit(machine: &mut Machine, call: Call) -> Out {
    let (v, elem) = (addr(&call, 0), elem(machine, &call));
    let len = machine.len(v);
    if machine.cap(v) != len {
        machine.rebuffer(v, len, elem);
    }
    Ok(Vec::new())
}

// -------------------------------------------------------------------------
// String

pub(super) fn string_from(machine: &mut Machine, call: Call) -> Out {
    let (text, len) = (addr(&call, 0), word(&call.args[0][8..16]));
    let bytes = machine.bytes_at(text, len);
    Ok(holding(machine, &bytes))
}

pub(super) fn string_from_utf8(machine: &mut Machine, call: Call) -> Out {
    let v = scratch(machine);
    machine.memory.write(v, &call.args[0]);
    let (data, len, _) = machine.elements(v, call.tys[0], 0);
    let bytes = machine.bytes_at(data, len);
    match std::str::from_utf8(&bytes).is_ok() {
        true => Ok(machine.optional(call.ret, Some(&call.args[0]))),
        false => Ok(machine.optional(call.ret, None)),
    }
}

/// `s.as_str()` and `s.as_bytes()`: a reference to the bytes.
pub(super) fn string_view(machine: &mut Machine, call: Call) -> Out {
    let v = addr(&call, 0);
    let TyKind::Ref { to, .. } = machine.db.types.kind(call.tys[0]).clone() else {
        unreachable!("by reference")
    };
    let (data, len, _) = machine.elements(v, to, 0);
    Ok(machine.fat(data, len))
}

/// `s.into_bytes()`: the same three words, now a `Vec(u8)`.
pub(super) fn string_into_bytes(_: &mut Machine, call: Call) -> Out {
    Ok(call.args[0].clone())
}

pub(super) fn string_push(machine: &mut Machine, call: Call) -> Out {
    let c = char::from_u32(word(&call.args[1]) as u32).expect("a `char` holds a Unicode scalar value");
    let mut buf = [0u8; 4];
    let bytes = c.encode_utf8(&mut buf).as_bytes().to_vec();
    let byte = machine.db.types.prim(Prim::U8);
    machine.push_bytes(addr(&call, 0), &bytes, bytes.len() as u64, byte);
    Ok(Vec::new())
}

pub(super) fn string_push_str(machine: &mut Machine, call: Call) -> Out {
    let (text, len) = (addr(&call, 1), word(&call.args[1][8..16]));
    let bytes = machine.bytes_at(text, len);
    let byte = machine.db.types.prim(Prim::U8);
    machine.push_bytes(addr(&call, 0), &bytes, bytes.len() as u64, byte);
    Ok(Vec::new())
}

pub(super) fn string_truncate(machine: &mut Machine, call: Call) -> Out {
    let (v, n) = (addr(&call, 0), int(&call, 1));
    if n < 0 {
        return machine.out_of_bounds();
    }
    let n = n as u64;
    if n < machine.len(v) {
        let byte = machine.memory.read(machine.element(v, n, 1), 1)[0];
        // A UTF-8 continuation byte is `0b10xx_xxxx`.
        if (byte & 0xC0) == 0x80 {
            return machine.fail(ComptimeErrorKind::Trap(Trap::CharBoundary));
        }
        machine.set_len(v, n);
    }
    Ok(Vec::new())
}

// -------------------------------------------------------------------------
// str

/// The bytes of the `&str` or `&[u8]` argument `index`.
fn text(machine: &Machine, call: &Call, index: usize) -> Vec<u8> {
    machine.bytes_at(addr(call, index), word(&call.args[index][8..16]))
}

/// `s.len()` of a `&str`: its second word.
pub(super) fn str_len(_: &mut Machine, call: Call) -> Out {
    Ok(call.args[0][8..16].to_vec())
}

/// `s.as_bytes()` of a `&str`: the same two words.
pub(super) fn str_as_bytes(_: &mut Machine, call: Call) -> Out {
    Ok(call.args[0].clone())
}

pub(super) fn str_from_utf8(machine: &mut Machine, call: Call) -> Out {
    let bytes = text(machine, &call, 0);
    match std::str::from_utf8(&bytes).is_ok() {
        true => Ok(machine.optional(call.ret, Some(&call.args[0]))),
        false => Ok(machine.optional(call.ret, None)),
    }
}

pub(super) fn str_eq(machine: &mut Machine, call: Call) -> Out {
    Ok(vec![u8::from(text(machine, &call, 0) == text(machine, &call, 1))])
}

pub(super) fn str_cmp(machine: &mut Machine, call: Call) -> Out {
    let order = text(machine, &call, 0).cmp(&text(machine, &call, 1));
    let name = match order {
        std::cmp::Ordering::Less => "Less",
        std::cmp::Ordering::Equal => "Equal",
        std::cmp::Ordering::Greater => "Greater",
    };
    let TyKind::Named { def, .. } = machine.db.types.kind(call.ret).clone() else {
        unreachable!("`Ordering`")
    };
    let symbol = machine.db.interner.intern(name);
    let value = items::variant_value(machine.db, def, symbol).expect("`Ordering` has its three variants");
    let size = machine.size(call.ret);
    Ok(super::memory::bytes_of(value as u64, size))
}
