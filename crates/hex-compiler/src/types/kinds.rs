//! The core traits that follow from what a type is made of, each a rule here:
//! `Copy` (spec 10.3.3), `Bits` (10.17.9), `Send` and `Sync` (10.24.1), the
//! call traits of functions and closures (10.14.4), and `Reflect` (7.2.7).
//!
//! A declared type has `Copy` and `Bits` only through an impl, which `impls`
//! checks with what is here.

use hex_syntax::{fx::HashMap, list::List, stack};

use super::{
    closures::{self, CallKind},
    impls::Head,
    items::Repr,
    subst::{Fit, Match, Subst},
    traits::{self, Answer, Env, all, solve},
    ty::{Arg, Field, FnMarks, TyId, TyKind, ValueId},
    values,
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
};

/// The markers that hold for a type when they hold for what it is made of,
/// even when that comes back to the type itself behind a pointer.
pub fn is_marker(db: &Db, def: DefId) -> bool {
    matches!(db.core_name(def), Some("Send" | "Sync"))
}

/// The traits no impl can give (spec 5.2.16, 5.9.1, 7.2.7, 11.3.16).
pub fn is_compiler_only(name: &str) -> bool {
    matches!(name, "Reflect" | "Sized" | "Lane" | "Int" | "Float" | "Pattern")
}

/// The traits that a pattern type implements, each as the type that it is on does (spec
/// 5.10.13).
pub fn is_kept_by_patterns(name: &str) -> bool {
    matches!(
        name,
        "Copy" | "Clone" | "Eq" | "Ord" | "Hash" | "Debug" | "Format" | "Send" | "Sync" | "Reflect"
    )
}

/// The traits that only the package of a type implements for it (spec 6.2.5).
pub fn is_owners_only(name: &str) -> bool {
    matches!(name, "Drop" | "Copy" | "Bits" | "Send" | "Sync")
}

/// Whether calling a function value with these marks is safe, so that it has
/// the call traits (spec 10.22.17).
pub fn is_safe_to_call(marks: FnMarks) -> bool {
    !marks.is_unsafe && marks.abi.is_none()
}

/// The answer of the rule for the trait `def`. `None` when it has none, or
/// leaves the type to its impls.
pub fn solve_by_rule(db: &mut Db, env: Env, def: DefId, args: List<Arg>, ty: TyId) -> Option<Answer> {
    match db.core_name(def)? {
        "Copy" => copy(db, env, def, ty),
        "Bits" => match db.types.kind(ty) {
            TyKind::Named { .. } => None,
            _ => Some(Answer::from_truth(
                bits(db, env, def, ty, &mut HashMap::default()).map(|extent| extent.is_some()),
            )),
        },
        "Send" => threads(db, env, def, ty, true),
        "Sync" => threads(db, env, def, ty, false),
        "Reflect" => Some(Answer::from_truth(reflect(db, env, def, ty))),
        "Clone" => match db.types.kind(ty) {
            TyKind::Closure { .. } => Some(Answer::from_truth(captured(db, env, def, ty))),
            _ => None,
        },
        name @ ("Call" | "CallMut" | "CallOnce") => {
            let asked = CallKind::of_trait(name);
            let (params, kind) = match db.types.kind(ty) {
                TyKind::Closure { id, args: own } => {
                    let kind = db.closures[id.0 as usize].kind;
                    (closures::signature(db, env, id, own).0, kind)
                }
                TyKind::Fn { marks, params, .. } if is_safe_to_call(marks) => (params, Some(CallKind::Call)),
                TyKind::FnDef { def, args } if !db.signature(def).marks.is_unsafe => {
                    (closures::declared(db, env, def, args).0, Some(CallKind::Call))
                }
                _ => return None,
            };
            db.solver.guessed |= kind.is_none() && (asked != CallKind::CallOnce);
            let own = traits::call_args(db, params);
            Some(match (Match::new(&mut db.types).args(args, own), kind) {
                (Fit::No, _) => Answer::No,
                (_, Some(kind)) if kind > asked => Answer::No,
                _ => Answer::builtin(own),
            })
        }
        _ => None,
    }
}

/// The types that a value of the type `ty` holds in itself, in order.
pub fn held_by_value(db: &mut Db, env: Env, ty: TyId) -> Vec<TyId> {
    let kind = db.types.kind(ty);
    match kind {
        TyKind::Named { def, args } => traits::field_tys(db, env, def, args),
        TyKind::Array(of, _) | TyKind::Slice(of) | TyKind::Simd(of, _) => vec![of],
        TyKind::Closure { .. } => closures::held(db, env, ty).unwrap_or_default(),
        TyKind::Record { fields, .. } => db.types.list(fields).iter().map(|&(_, ty)| ty).collect(),
        _ => Vec::new(),
    }
}

/// The index and the type of the field `name` of the struct `ty`.
pub fn field_of(db: &mut Db, env: Env, ty: TyId, name: Field) -> Option<(u32, TyId)> {
    let index = match db.types.kind(ty) {
        TyKind::Named { def, .. } => db.fields(def).fields.iter().position(|field| field.name == name),
        TyKind::Record { fields, .. } => db.types.list(fields).iter().position(|&(own, _)| own == name),
        _ => None,
    }?;
    Some((index as u32, held_by_value(db, env, ty)[index]))
}

/// Whether dropping a value of the type `ty` may run any code (spec 10.4.9). A
/// parameter without the bound `Copy` counts as one that does. `known` keeps the
/// answers for the declaration `env`.
pub fn needs_drop(db: &mut Db, env: Env, ty: TyId, known: &mut HashMap<TyId, bool>) -> bool {
    match db.types.kind(ty) {
        TyKind::Own(_) | TyKind::Any { .. } => return true,
        TyKind::Named { .. }
        | TyKind::Record { .. }
        | TyKind::Closure { .. }
        | TyKind::Array(..)
        | TyKind::Slice(_)
        | TyKind::Param(_)
        | TyKind::Assoc { .. }
        | TyKind::Opaque { .. }
        | TyKind::Call { .. } => {}
        _ => return false,
    }
    if let Some(&answer) = known.get(&ty) {
        return answer;
    }
    // A type that holds itself has an error where it is declared.
    known.insert(ty, false);
    let answer = stack::deep(|| drop_runs(db, env, ty, known));
    known.insert(ty, answer);
    answer
}

fn drop_runs(db: &mut Db, env: Env, ty: TyId, known: &mut HashMap<TyId, bool>) -> bool {
    let copy = db.core_def("Copy");
    if copy.is_some_and(|copy| solve(db, env, copy, List::EMPTY, ty).truth() == Some(true)) {
        return false;
    }
    match db.types.kind(ty) {
        TyKind::Named { def, .. } => {
            let drop = db.core_def("Drop");
            if drop.is_some_and(|drop| traits::impl_for(db, drop, def).is_some()) {
                return true;
            }
            // Nothing says what a raw union holds (spec 10.17.7).
            if db.fields(def).raw {
                return false;
            }
        }
        TyKind::Record { .. } | TyKind::Closure { .. } | TyKind::Array(..) | TyKind::Slice(_) => {}
        _ => return true,
    }
    let held = held_by_value(db, env, ty);
    held.into_iter().any(|part| needs_drop(db, env, part, known))
}

/// Whether a value of the type `ty` has an `UnsafeCell` in itself, or may have
/// one (spec 10.2.7).
pub fn holds_cell(db: &mut Db, env: Env, ty: TyId) -> bool {
    stack::deep(|| {
        match db.types.kind(ty) {
            TyKind::Named { def, .. } => {
                if db.core_name(def) == Some("UnsafeCell") {
                    return true;
                }
            }
            TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Opaque { .. } | TyKind::Call { .. } => return true,
            TyKind::Any { .. } => return true,
            _ => {}
        }
        let held = held_by_value(db, env, ty);
        held.into_iter().any(|part| holds_cell(db, env, part))
    })
}

/// Whether `ty` itself has no fixed size, so that it is only behind a pointer
/// (spec 5.2.13).
pub fn is_unsized(db: &Db, ty: TyId) -> bool {
    matches!(db.types.kind(ty), TyKind::Str | TyKind::Slice(_) | TyKind::Any { .. }) || is_foreign(db, ty)
}

pub fn is_foreign(db: &Db, ty: TyId) -> bool {
    matches!(db.types.kind(ty), TyKind::Named { def, .. } if db.def(def).kind == DefKind::ForeignType)
}

/// Whether `ty` is a packed struct, whose fields are not places of their own (spec
/// 5.8.3).
pub fn is_packed(db: &mut Db, ty: TyId) -> bool {
    match db.types.kind(ty) {
        TyKind::Named { def, .. } => (db.def(def).kind == DefKind::Struct) && db.fields(def).backing.is_some(),
        _ => false,
    }
}

/// The bits a field of the type `ty` takes in a packed struct (spec 5.8.2).
/// `None` when it cannot be one.
pub fn packed_width(db: &mut Db, ty: TyId) -> Option<u32> {
    match db.types.kind(ty) {
        TyKind::Bool => Some(1),
        TyKind::Int { bits, .. } => Some(bits.into()),
        TyKind::Size { .. } => Some(db.target().word_bits()),
        TyKind::Named { def, .. } => {
            let backing = db.fields(def).backing;
            let kind = db.def(def).kind;
            match kind {
                DefKind::Struct => packed_width(db, backing?),
                DefKind::Union if values::is_all_void(db, def) => match backing {
                    Some(backing) => packed_width(db, backing),
                    None => Some(values::TAG_BITS),
                },
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether every type that `ty` holds implements `def`.
fn all_held(db: &mut Db, env: Env, def: DefId, ty: TyId) -> Option<bool> {
    let mut held = held_by_value(db, env, ty);
    held.sort();
    held.dedup();
    let truths: Vec<_> = held
        .into_iter()
        .map(|ty| solve(db, env, def, List::EMPTY, ty).truth())
        .collect();
    all(truths)
}

/// Whether every capture of the closure type `ty` implements `def` (spec
/// 10.14.5).
fn captured(db: &mut Db, env: Env, def: DefId, ty: TyId) -> Option<bool> {
    closures::held(db, env, ty)?;
    all_held(db, env, def, ty)
}

/// Spec 10.3.3. A declared type is left to its impl.
fn copy(db: &mut Db, env: Env, def: DefId, ty: TyId) -> Option<Answer> {
    let truth = match db.types.kind(ty) {
        TyKind::Closure { .. } => captured(db, env, def, ty),
        TyKind::Bool
        | TyKind::Char
        | TyKind::Void
        | TyKind::Never
        | TyKind::Module
        | TyKind::Type(_)
        | TyKind::Int { .. }
        | TyKind::Size { .. }
        | TyKind::Float { .. }
        | TyKind::Raw { .. }
        | TyKind::Fn { .. }
        | TyKind::FnDef { .. }
        | TyKind::Simd(..) => Some(true),
        TyKind::Ref { mutable, .. } => Some(!mutable),
        TyKind::Str | TyKind::Any { .. } | TyKind::Slice(_) | TyKind::Own(_) => Some(false),
        TyKind::Array(..) | TyKind::Record { .. } => all_held(db, env, def, ty),
        _ => return None,
    };
    Some(Answer::from_truth(truth))
}

/// Whether code may look at `ty`: every type parameter in it says so (spec
/// 7.2.7).
fn reflect(db: &mut Db, env: Env, def: DefId, ty: TyId) -> Option<bool> {
    if !db.types.is_open(Arg::Ty(ty)) {
        return Some(true);
    }
    let mut parts = Vec::new();
    db.types.each_ty_part(db.types.kind(ty), &mut |part| parts.push(part));
    let truths: Vec<_> = parts
        .into_iter()
        .map(|part| solve(db, env, def, List::EMPTY, part).truth())
        .collect();
    all(truths)
}

// -------------------------------------------------------------------------
// Bits

/// What `Bits` needs to know of the types that make up another.
#[derive(Clone, Copy)]
struct Extent {
    /// In bytes. When it is not `exact`, the size is some multiple of `align`.
    size: u64,
    align: Align,
    exact: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Align {
    Bytes(u64),
    /// That of this type, which follows an argument.
    Of(TyId),
}

impl Extent {
    fn of(size: u64, align: u64) -> Extent {
        Extent { size, align: Align::Bytes(align), exact: true }
    }

    /// The extent of `ty` when only its arguments tell it.
    fn open(ty: TyId) -> Extent {
        Extent { size: 0, align: Align::Of(ty), exact: false }
    }

    fn known_align(self) -> Option<u64> {
        match self.align {
            Align::Bytes(align) => Some(align),
            Align::Of(_) => None,
        }
    }
}

/// The extent of parts that all have the alignment of one type, which an
/// argument decides: nothing can be between them, or after the last.
fn aligned_alike(parts: &[Extent]) -> Option<Extent> {
    let (first, rest) = parts.split_first()?;
    let same = matches!(first.align, Align::Of(_)) && rest.iter().all(|part| part.align == first.align);
    same.then_some(Extent { size: 0, exact: false, ..*first })
}

/// How many types may make up one before it is taken to have no end.
const MOST_PARTS: usize = 4096;

/// The answers of `bits` so far, `None` for one being worked out.
type Extents = HashMap<TyId, Option<Option<Extent>>>;

/// Whether every pattern of a type's bytes is a value of it. `Some(None)` when
/// not, or when an argument may decide that. This asks less than `layout`,
/// which has no answer for a type with parameters.
fn bits(db: &mut Db, env: Env, def: DefId, ty: TyId, seen: &mut Extents) -> Option<Option<Extent>> {
    if let Some(&known) = seen.get(&ty) {
        return known;
    }
    // A type that holds itself has no size, which is an error where it is
    // declared.
    seen.insert(ty, None);
    if seen.len() > MOST_PARTS {
        return None;
    }
    let extent = stack::deep(|| extent_of(db, env, def, ty, seen));
    seen.insert(ty, extent);
    extent
}

fn extent_of(db: &mut Db, env: Env, def: DefId, ty: TyId, seen: &mut Extents) -> Option<Option<Extent>> {
    let whole = |bytes: u64| Some(Some(Extent::of(bytes, bytes)));
    match db.types.kind(ty) {
        TyKind::Int { bits, .. } if matches!(bits, 8 | 16 | 32 | 64) => whole(u64::from(bits) / 8),
        TyKind::Size { .. } => whole(db.target().word_bytes()),
        TyKind::Float { bits } => whole(u64::from(bits) / 8),
        TyKind::Array(elem, len) => {
            let Some(elem) = bits(db, env, def, elem, seen)? else { return Some(None) };
            Some(Some(match known(db, len) {
                Some(len) => Extent { size: elem.size.saturating_mul(len), ..elem },
                None => Extent { size: 0, exact: false, ..elem },
            }))
        }
        TyKind::Simd(elem, lanes) => {
            let Some(elem) = bits(db, env, def, elem, seen)? else { return Some(None) };
            Some(Some(match known(db, lanes) {
                Some(lanes) if elem.exact => {
                    let size = elem.size.saturating_mul(lanes);
                    Extent::of(size, size.clamp(1, 64))
                }
                _ => Extent::open(ty),
            }))
        }
        // Its impl says that it is, and what is known of its size is told by
        // its fields.
        TyKind::Named { .. } => match solve(db, env, def, List::EMPTY, ty).truth()? {
            true => declared_extent(db, env, def, ty, seen),
            false => Some(None),
        },
        TyKind::Record { union: false, .. } => {
            let parts = held_by_value(db, env, ty);
            in_order(db, env, def, (&parts, Repr::default()), seen)
        }
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Opaque { .. } | TyKind::Call { .. } => {
            let known = solve(db, env, def, List::EMPTY, ty).truth()?;
            Some(known.then_some(Extent::open(ty)))
        }
        TyKind::Error(_) | TyKind::Var { .. } => None,
        _ => Some(None),
    }
}

/// The value of a length, when it is known.
fn known(db: &Db, value: ValueId) -> Option<u64> {
    let value = db.types.value(value).as_constant()?;
    u64::try_from(value).ok()
}

/// Whether what the declared type `ty` is made of lets it be `Bits`, for every
/// argument its parameters may have where this is asked (spec 5.8.5,
/// 10.17.9).
pub fn may_be_bits(db: &mut Db, env: Env, def: DefId, ty: TyId) -> bool {
    !matches!(declared_extent(db, env, def, ty, &mut HashMap::default()), Some(None))
}

fn declared_extent(db: &mut Db, env: Env, def: DefId, ty: TyId, seen: &mut Extents) -> Option<Option<Extent>> {
    let TyKind::Named { def: named, args } = db.types.kind(ty) else { return Some(None) };
    let fields = db.fields(named);
    let parts = held_by_value(db, env, ty);
    match db.def(named).kind {
        DefKind::Struct if let Some(backing) = fields.backing => {
            for part in parts {
                if !is_any_pattern(db, env, def, part)? {
                    return Some(None);
                }
            }
            bits(db, env, def, backing, seen)
        }
        DefKind::Struct => {
            let mut repr = fields.repr;
            if let Some(align) = repr.align
                && let Arg::Value(align) = Subst::of(named, args).arg(db, env, Arg::Value(align))
            {
                repr.align = Some(align);
            }
            in_order(db, env, def, (&parts, repr), seen)
        }
        DefKind::Union if fields.raw => at_once(db, env, def, &parts, seen),
        DefKind::Union if fields.open => {
            let u32_ty = db
                .types
                .intern(TyKind::Int { signed: false, bits: values::TAG_BITS as u8 });
            bits(db, env, def, fields.backing.unwrap_or(u32_ty), seen)
        }
        _ => Some(None),
    }
}

/// Whether every pattern of the bits that a field of the type `ty` has in a
/// packed struct is a value of it (spec 5.8.5).
fn is_any_pattern(db: &mut Db, env: Env, def: DefId, ty: TyId) -> Option<bool> {
    match db.types.kind(ty) {
        TyKind::Bool | TyKind::Int { .. } | TyKind::Size { .. } => Some(true),
        TyKind::Named { def: named, .. } if values::is_all_void(db, named) => {
            let fields = db.fields(named);
            let width = packed_width(db, ty)?;
            Some(fields.open || ((fields.tags.len() as u128) == (1u128 << width)))
        }
        _ => solve(db, env, def, List::EMPTY, ty).truth(),
    }
}

/// The extent of a raw union, one of whose fields must be as large as it.
fn at_once(db: &mut Db, env: Env, def: DefId, parts: &[TyId], seen: &mut Extents) -> Option<Option<Extent>> {
    let mut held = Vec::with_capacity(parts.len());
    for &part in parts {
        let Some(part) = bits(db, env, def, part, seen)? else { return Some(None) };
        held.push(part);
    }
    // The largest of them needs nothing after it.
    if let Some(whole) = aligned_alike(&held) {
        return Some(Some(whole));
    }
    let size = held.iter().map(|part| part.size).max().unwrap_or(0);
    let align = held.iter().filter_map(|part| part.known_align()).max().unwrap_or(1);
    let is_full = held.iter().all(|part| part.exact) && size.is_multiple_of(align);
    Some(is_full.then_some(Extent::of(size, align)))
}

/// The extent of a struct with fields of the types `parts`, which must have no
/// padding.
fn in_order(
    db: &mut Db,
    env: Env,
    def: DefId,
    (parts, repr): (&[TyId], Repr),
    seen: &mut Extents,
) -> Option<Option<Extent>> {
    let mut held = Vec::with_capacity(parts.len());
    for &part in parts {
        let Some(part) = bits(db, env, def, part, seen)? else { return Some(None) };
        held.push(part);
    }
    let raised = match repr.align {
        Some(align) => match known(db, align) {
            Some(align) => align,
            None => return Some(None),
        },
        None => 1,
    };
    // One field alone has no padding, whatever it is.
    if raised == 1 {
        let whole = match held[..] {
            [part] => Some(part),
            _ => aligned_alike(&held),
        };
        if whole.is_some() {
            return Some(whole);
        }
    }
    let (mut size, mut align) = (0u64, raised);
    for part in &held {
        let Some(part_align) = part.known_align() else { return Some(None) };
        // Only in C's order can there be a gap before a field.
        if repr.c && !size.is_multiple_of(part_align) {
            return Some(None);
        }
        size = size.saturating_add(part.size);
        align = align.max(part_align);
    }
    // A size that is not known is still a multiple of the field's alignment.
    let fills = |part: &Extent| part.exact || part.known_align().is_some_and(|own| own >= align);
    let is_full = held.iter().all(fills) && size.is_multiple_of(align);
    Some(is_full.then_some(Extent {
        size,
        align: Align::Bytes(align),
        exact: held.iter().all(|part| part.exact),
    }))
}

// -------------------------------------------------------------------------
// Threads

/// `Send`, or `Sync` when `moves` is false (spec 10.24.1). An `unsafe impl`
/// for a declared type stands in place of the rule.
fn threads(db: &mut Db, env: Env, def: DefId, ty: TyId, moves: bool) -> Option<Answer> {
    let truth = match db.types.kind(ty) {
        TyKind::Raw { .. } | TyKind::Any { .. } => Some(false),
        TyKind::Ref { mutable, to, .. } => {
            let through = match (moves, mutable) {
                (true, false) => db.core_def("Sync")?,
                _ => def,
            };
            solve(db, env, through, List::EMPTY, to).truth()
        }
        TyKind::Own(to) => solve(db, env, def, List::EMPTY, to).truth(),
        // It is changed through a `&`, and nothing orders that between threads.
        TyKind::Named { def: named, .. } if !moves && (db.core_name(named) == Some("UnsafeCell")) => Some(false),
        TyKind::Named { def: named, .. } => {
            let written = db.impl_table().of_trait.contains_key(&(def, Head::Named(named)));
            // What a foreign type holds is not known.
            if written || is_foreign(db, ty) {
                return None;
            }
            all_held(db, env, def, ty)
        }
        TyKind::Array(..) | TyKind::Slice(_) | TyKind::Record { .. } => all_held(db, env, def, ty),
        TyKind::Closure { .. } => captured(db, env, def, ty),
        TyKind::Error(_) => None,
        _ => Some(true),
    };
    Some(Answer::from_truth(truth))
}
