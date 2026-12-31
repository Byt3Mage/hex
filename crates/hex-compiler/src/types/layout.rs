//! Where a value of each type is kept in memory: its size, its alignment, the
//! offset of each part, and how the variant of a union is told (spec 5.3.7,
//! 5.7.3, 10.17.1, and 12.8.5). There is one answer for a type, which code run
//! at compile time and generated code both follow.
//!
//! Only a type with no parameters left has a layout.

use std::{cmp::Reverse, rc::Rc};

use hex_syntax::{list::List, stack};

use super::{
    closures,
    items::Repr,
    sets,
    subst::Subst,
    traits::{self, Env},
    ty::{Arg, TyId, TyKind, ValueId},
    value::{Call, Op, Value},
    values::TAG_BITS,
};
use crate::{
    bodies::tree::FnRef,
    db::Db,
    resolve::{DefId, DefKind},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub size: u64,
    /// A power of two that divides `size`.
    pub align: u64,
    /// The offset of each part, in declaration order: a field, a capture, or
    /// the payload of a variant. The elements of an array and the bits of a
    /// packed struct are not listed.
    pub offsets: Vec<u64>,
    /// `None` for what is not a tagged union.
    pub tag: Option<Tag>,
    /// Values that no value of the type is stored as.
    pub unused: Option<Unused>,
}

/// How the variant that a value holds is told.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tag {
    /// An integer of `bytes` bytes at offset 0. `values` has the one for each
    /// variant, as it is stored.
    Stored { bytes: u64, values: Vec<u64> },
    /// An `Option` is `.none` when the integer of `bytes` bytes at `offset` is
    /// `none`, which the type of its value never stores there.
    Unused { offset: u64, bytes: u64, none: u64 },
}

/// The `count` values from `first` on, of the integer of `bytes` bytes at
/// `offset`. They wrap around after the largest one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unused {
    pub offset: u64,
    pub bytes: u64,
    pub first: u64,
    pub count: u64,
}

/// Why a type has no layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoLayout {
    /// It holds a type of no fixed size, which is this one.
    Unsized(TyId),
    /// It depends on this type, which is not known yet.
    Open(TyId),
    /// This type takes more than `Target::most_bytes`.
    TooLarge(TyId),
    /// This type is declared with an alignment that is not a power of two.
    NotAPower { ty: TyId, align: u64 },
    /// This type is declared with less than its natural alignment.
    TooSmall { ty: TyId, align: u64, natural: u64 },
    /// It has an error, which is reported where it is declared.
    Failed,
}

/// How deeply types may hold one another by value. Only one with no end, which
/// is an error where it is declared, goes past this.
const DEEPEST: usize = 4096;

impl Layout {
    /// Where its part of this index is, or its tag for `None`.
    pub fn offset_of(&self, part: Option<u32>) -> u64 {
        match (part, &self.tag) {
            (Some(part), _) => self.offsets.get(part as usize).copied().unwrap_or(0),
            (None, &Some(Tag::Unused { offset, .. })) => offset,
            (None, _) => 0,
        }
    }

    fn scalar(bytes: u64) -> Layout {
        Layout {
            size: bytes,
            align: bytes.max(1),
            offsets: Vec::new(),
            tag: None,
            unused: None,
        }
    }

    /// An integer or another scalar of `bytes` bytes, of which `count` values
    /// from `first` on are never stored.
    fn with_unused(bytes: u64, first: u64, count: u64) -> Layout {
        let unused = Unused { offset: 0, bytes, first, count };
        Layout {
            unused: (count > 0).then_some(unused),
            ..Layout::scalar(bytes)
        }
    }
}

impl Unused {
    fn at(self, offset: u64) -> Unused {
        Unused { offset: self.offset + offset, ..self }
    }
}

/// The largest value of `bytes` bytes.
fn most(bytes: u64) -> u64 {
    u64::MAX >> (64 - (bytes * 8))
}

fn padded(size: u64, align: u64) -> Option<u64> {
    size.checked_next_multiple_of(align)
}

/// The smallest of 1, 2, 4, or 8 bytes that hold `bits` bits (spec 5.1.11).
fn bytes_for(bits: u32) -> u64 {
    u64::from(bits.div_ceil(8).next_power_of_two())
}

/// The longest run of values of `bytes` bytes that are not among `used`, which
/// may go past the largest value and on from 0.
fn free_run(bytes: u64, used: &[u64]) -> Option<Unused> {
    let most = most(bytes);
    let mut used = used.to_vec();
    used.sort_unstable();
    used.dedup();
    let (&least, _) = used.split_first()?;
    let next = used.iter().copied().skip(1).chain([least]);
    let run = |(used, next): (u64, u64)| Unused {
        offset: 0,
        bytes,
        first: used.wrapping_add(1) & most,
        // One value alone leaves every other, which this wraps around to.
        count: next.wrapping_sub(used).wrapping_sub(1) & most,
    };
    let longest = used.iter().copied().zip(next).map(run).max_by_key(|run| run.count)?;
    (longest.count > 0).then_some(longest)
}

/// The layout of `ty`, which has no parameters.
pub(crate) fn layout(db: &mut Db, ty: TyId) -> Result<Rc<Layout>, NoLayout> {
    let ty = db.types.erase(ty);
    if let Some(known) = db.layouts.done.get(&ty) {
        return known.clone();
    }
    if db.layouts.running.contains(&ty) || (db.layouts.running.len() > DEEPEST) {
        return Err(NoLayout::Failed);
    }
    db.layouts.running.push(ty);
    let found = stack::deep(|| find(db, ty));
    db.layouts.running.pop();
    let found = match found {
        Ok(layout) if layout.size > db.target().most_bytes() => Err(NoLayout::TooLarge(ty)),
        found => found.map(Rc::new),
    };
    // An answer found while a type around it was being laid out may only stand
    // for that type holding itself.
    if (found != Err(NoLayout::Failed)) || db.layouts.running.is_empty() {
        db.layouts.done.insert(ty, found.clone());
    }
    if found.is_ok() {
        db.needs_blocks(ty);
    }
    found
}

/// How large a type is, as far as that is known.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Extent {
    Bytes(u64),
    /// That of a pointer to this type, which may have no size, or be a trait object.
    PointerTo(TyId),
    /// It depends on this type.
    Open(TyId),
}

/// How large `ty` is, in a body that may have parameters. `None` when it has an error,
/// or no size.
pub fn extent(db: &mut Db, env: Env, ty: TyId) -> Option<Extent> {
    // What a `some(...)` stands for is not known to the code that has one.
    if db.types.has_opaques(Arg::Ty(ty)) {
        return Some(Extent::Open(ty));
    }
    match layout(db, ty) {
        Ok(layout) => return Some(Extent::Bytes(layout.size)),
        Err(NoLayout::Open(_)) => {}
        Err(_) => return None,
    }
    let mut inner = ty;
    if let TyKind::Named { def, args } = db.types.kind(ty)
        && (db.core_name(def) == Some("Option"))
        && let &[Arg::Ty(some)] = db.types.list(args)
    {
        // It is as large as the pointer that it may hold (spec 5.7.3).
        inner = some;
    }
    let (TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to)) = db.types.kind(inner) else {
        return Some(Extent::Open(ty));
    };
    let is_sized = db.core_def("Sized").is_some_and(|sized| {
        let answer = traits::solve(db, env, sized, List::EMPTY, to);
        answer.truth() == Some(true)
    });
    Some(match is_sized {
        true => Extent::Bytes(db.target().word_bytes()),
        false => Extent::PointerTo(to),
    })
}

/// The size of `ty` as a value that a type can hold, with the `sizeof(T)` of each part
/// that is not known, so that two types of equal values have one size. `None` when it has
/// none.
pub fn size_value(db: &mut Db, env: Env, ty: TyId) -> Option<Value> {
    match extent(db, env, ty)? {
        Extent::Bytes(size) => return Some(Value::constant(size.into())),
        Extent::PointerTo(_) => return None,
        Extent::Open(_) => {}
    }
    if let TyKind::Array(elem, len) = db.types.kind(ty) {
        let elem = size_value(db, env, elem)?;
        let at = db.place_of(env);
        return Value::op(Op::Mul, &elem, &db.types.value(len).clone(), at).ok();
    }
    let def = db.core_path(&["mem", "sizeof"])?;
    let ty = db.types.erase(ty);
    let args = db.types.list_of(&[Arg::Ty(ty)]);
    Some(Value::call(Call { def, args }))
}

fn find(db: &mut Db, ty: TyId) -> Result<Layout, NoLayout> {
    Ok(match db.types.kind(ty) {
        // What a `u8` holds besides 0 and 1.
        TyKind::Bool => Layout::with_unused(1, 2, 254),
        TyKind::Char => {
            let first = u64::from(u32::from(char::MAX)) + 1;
            Layout::with_unused(4, first, (most(4) - first) + 1)
        }
        TyKind::Void | TyKind::Never => Layout::scalar(0),
        TyKind::Int { signed, bits } => {
            let bits = u32::from(bits);
            let bytes = bytes_for(bits);
            let stored = (bytes * 8) as u32;
            if bits == stored {
                Layout::scalar(bytes)
            } else {
                // The bits past the type's copy its sign, so the unused values
                // are between the largest and the smallest one.
                let first = 1u64 << (if signed { bits - 1 } else { bits });
                let count = (most(bytes) - (most(bytes) >> (stored - bits))).max(1);
                Layout::with_unused(bytes, first, count)
            }
        }
        TyKind::Size { .. } => Layout::scalar(db.target().word_bytes()),
        TyKind::Pattern { base, set } => {
            let ranges = db.types.known_set(set).ok_or(NoLayout::Open(ty))?;
            let bytes = layout(db, base)?.size;
            Layout {
                unused: sets::unused(&ranges, bytes),
                ..Layout::scalar(bytes)
            }
        }
        // No function is at address 0.
        TyKind::Fn { .. } => Layout::with_unused(db.target().word_bytes(), 0, 1),
        TyKind::Float { bits } => Layout::scalar(u64::from(bits) / 8),
        TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => pointer(db, to)?,
        TyKind::Array(elem, len) => {
            let len = constant(db, ty, len)?;
            let elem = layout(db, elem)?;
            let size = elem.size.checked_mul(len).ok_or(NoLayout::TooLarge(ty))?;
            Layout { size, align: elem.align, ..Layout::scalar(0) }
        }
        TyKind::Simd(elem, lanes) => {
            let lanes = constant(db, ty, lanes)?;
            let size = layout(db, elem)?.size * lanes;
            Layout { align: size.clamp(1, 64), ..Layout::scalar(size) }
        }
        TyKind::Named { def, args } => named(db, ty, def, args)?,
        TyKind::Record { union, fields } => {
            let parts: Vec<TyId> = db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
            let parts = all(db, &parts)?;
            match union {
                true => {
                    let tags: Vec<i128> = (0..parts.len() as i128).collect();
                    tagged(ty, u64::from(TAG_BITS / 8), &tags, &parts)?
                }
                false => sequence(ty, &parts, false)?,
            }
        }
        TyKind::Closure { .. } => {
            let captures = closures::held(db, None, ty).ok_or(NoLayout::Failed)?;
            let captures = all(db, &captures)?;
            sequence(ty, &captures, false)?
        }
        TyKind::FnDef { .. } => sequence(ty, &[], false)?,
        TyKind::Opaque { def, index, args } => {
            let of = db.solid(FnRef { def, args });
            let chosen = db.body(of.def).opaques.get(index as usize).copied();
            let chosen = chosen.ok_or(NoLayout::Failed)?;
            let chosen = db.member_subst(of.def, of.args).ty(db, None, chosen);
            Layout::clone(&*layout(db, chosen)?)
        }
        // At compile time a type or a module is a number, and at run time there is none.
        TyKind::Type(_) | TyKind::Module => Layout::scalar(8),
        TyKind::Str | TyKind::Slice(_) | TyKind::Any { .. } => return Err(NoLayout::Unsized(ty)),
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var { .. } | TyKind::Carried(_) => {
            return Err(NoLayout::Open(ty));
        }
        TyKind::Error(_) => return Err(NoLayout::Failed),
    })
}

fn all(db: &mut Db, tys: &[TyId]) -> Result<Vec<Rc<Layout>>, NoLayout> {
    tys.iter().map(|&ty| layout(db, ty)).collect()
}

/// The value of a length in `ty`.
fn constant(db: &Db, ty: TyId, value: ValueId) -> Result<u64, NoLayout> {
    let value = db.types.value(value).as_constant().ok_or(NoLayout::Open(ty))?;
    u64::try_from(value).map_err(|_| NoLayout::Failed)
}

/// A reference or a raw pointer to a `to`: its address, then the length of a
/// slice, or a vtable for each trait of a trait object. No address is 0.
fn pointer(db: &mut Db, to: TyId) -> Result<Layout, NoLayout> {
    let words = match db.types.kind(to) {
        TyKind::Str | TyKind::Slice(_) => 2,
        TyKind::Any { traits, .. } => 1 + (traits.len() as u64).max(1),
        TyKind::Error(_) => return Err(NoLayout::Failed),
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var { .. } => {
            return Err(NoLayout::Open(to));
        }
        _ => 1,
    };
    let word = db.target().word_bytes();
    Ok(Layout {
        size: word * words,
        ..Layout::with_unused(word, 0, 1)
    })
}

/// An `Option` of a `some`, when that has a value for `.none` which it never
/// stores (spec 5.7.3).
fn optional(db: &mut Db, some: TyId) -> Result<Option<Layout>, NoLayout> {
    let value = layout(db, some)?;
    let Some(unused) = value.unused else { return Ok(None) };
    let Unused { offset, bytes, first, count } = unused;
    let left = Unused {
        first: first.wrapping_add(1) & most(bytes),
        count: count - 1,
        ..unused
    };
    Ok(Some(Layout {
        size: value.size,
        align: value.align,
        offsets: vec![0, 0],
        tag: Some(Tag::Unused { offset, bytes, none: first }),
        unused: (left.count > 0).then_some(left),
    }))
}

/// A declared struct or union, or a foreign type.
fn named(db: &mut Db, ty: TyId, def: DefId, args: List<Arg>) -> Result<Layout, NoLayout> {
    if db.def(def).kind == DefKind::ForeignType {
        return Err(NoLayout::Unsized(ty));
    }
    if db.core_name(def) == Some("Option")
        && let &[Arg::Ty(some)] = db.types.list(args)
        && let Some(found) = optional(db, some)?
    {
        return Ok(found);
    }
    let fields = db.fields(def);
    let is_struct = db.def(def).kind == DefKind::Struct;
    if is_struct && let Some(backing) = fields.backing {
        return Ok(Layout::clone(&*layout(db, backing)?));
    }
    let parts = traits::field_tys(db, None, def, args);
    let parts = all(db, &parts)?;
    let mut found = if is_struct {
        sequence(ty, &parts, fields.repr.c)?
    } else if fields.raw {
        let align = parts.iter().map(|part| part.align).max().unwrap_or(1);
        let size = parts.iter().map(|part| part.size).max().unwrap_or(0);
        Layout {
            size: padded(size, align).ok_or(NoLayout::TooLarge(ty))?,
            align,
            offsets: vec![0; parts.len()],
            tag: None,
            unused: None,
        }
    } else {
        let u32_ty = db.types.intern(TyKind::Int { signed: false, bits: TAG_BITS as u8 });
        let tag = layout(db, fields.backing.unwrap_or(u32_ty))?;
        let mut found = tagged(ty, tag.size, &fields.tags, &parts)?;
        // An open one may hold any value of its tag's type (spec 5.3.8).
        if fields.open {
            found.unused = tag.unused;
        }
        found
    };
    if let Some(align) = declared_align(db, ty, def, args, fields.repr)? {
        if align < found.align {
            return Err(NoLayout::TooSmall { ty, align, natural: found.align });
        }
        found.align = align;
        found.size = padded(found.size, align).ok_or(NoLayout::TooLarge(ty))?;
    }
    // What is in it may change behind a shared reference, so nothing can be told
    // from its bytes.
    if db.core_name(def) == Some("UnsafeCell") {
        found.unused = None;
    }
    Ok(found)
}

/// The alignment that `#[repr(align(N))]` gives `ty`.
fn declared_align(db: &mut Db, ty: TyId, def: DefId, args: List<Arg>, repr: Repr) -> Result<Option<u64>, NoLayout> {
    let Some(align) = repr.align else { return Ok(None) };
    let Arg::Value(align) = Subst::of(def, args).arg(db, None, Arg::Value(align)) else {
        return Err(NoLayout::Failed);
    };
    let align = constant(db, ty, align)?;
    if !align.is_power_of_two() {
        return Err(NoLayout::NotAPower { ty, align });
    }
    Ok(Some(align))
}

/// The fields of a struct, `parts` in declaration order. They are stored in
/// that order when `declared`, and otherwise by falling alignment. The size of
/// a type is a multiple of its alignment, so that leaves no padding between
/// them (spec 5.3.7).
fn sequence(ty: TyId, parts: &[Rc<Layout>], declared: bool) -> Result<Layout, NoLayout> {
    let mut order: Vec<usize> = (0..parts.len()).collect();
    if !declared {
        order.sort_by_key(|&index| Reverse(parts[index].align));
    }
    let mut out = Layout { offsets: vec![0; parts.len()], ..Layout::scalar(0) };
    for index in order {
        let part = &parts[index];
        let offset = padded(out.size, part.align).ok_or(NoLayout::TooLarge(ty))?;
        out.offsets[index] = offset;
        out.size = offset.checked_add(part.size).ok_or(NoLayout::TooLarge(ty))?;
        out.align = out.align.max(part.align);
        if let Some(unused) = part.unused
            && out.unused.is_none_or(|best| unused.count > best.count)
        {
            out.unused = Some(unused.at(offset));
        }
    }
    out.size = padded(out.size, out.align).ok_or(NoLayout::TooLarge(ty))?;
    Ok(out)
}

/// A tagged union with a tag of `bytes` bytes, whose value for each variant is
/// in `tags` (spec 10.17.1).
fn tagged(ty: TyId, bytes: u64, tags: &[i128], payloads: &[Rc<Layout>]) -> Result<Layout, NoLayout> {
    let values: Vec<u64> = tags.iter().map(|&tag| (tag as u64) & most(bytes)).collect();
    if values.len() != payloads.len() {
        return Err(NoLayout::Failed);
    }
    let mut out = Layout::scalar(bytes);
    for payload in payloads {
        let offset = bytes.next_multiple_of(payload.align);
        let end = offset.checked_add(payload.size).ok_or(NoLayout::TooLarge(ty))?;
        out.offsets.push(offset);
        out.size = out.size.max(end);
        out.align = out.align.max(payload.align);
    }
    out.size = padded(out.size, out.align).ok_or(NoLayout::TooLarge(ty))?;
    out.unused = free_run(bytes, &values);
    out.tag = Some(Tag::Stored { bytes, values });
    Ok(out)
}
