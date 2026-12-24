//! The core traits that follow from what a type is made of, each a rule here:
//! `Copy` and `Discard`, which give a type its kind (spec 10.3), `Bits`
//! (10.17.9), `Send` and `Sync` (10.24.1), the call traits of function types
//! (10.14.4), and the conversions `From` that every type has (6.5.9, 6.5.10).

use hex_syntax::{fx::HashMap, list::List, stack};

use super::{
    closures::{self, CallKind},
    impls::Head,
    items::Repr,
    subst::{Fit, Match, Subst},
    traits::{self, Answer, Env, all, from_impls, solve},
    ty::{Arg, Bounds, TyId, TyKind, ValueId},
    values::{self, POINTER_BYTES},
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
};

/// The markers that hold for a type when they hold for what it is made of,
/// even when that comes back to the type itself behind a pointer.
pub fn is_marker(db: &Db, def: DefId) -> bool {
    matches!(db.core_name(def), Some("Copy" | "Discard" | "Bits" | "Send" | "Sync"))
}

/// The markers only the compiler implements (spec 10.13.10).
pub fn is_compiler_only(name: &str) -> bool {
    matches!(name, "Discard" | "Bits" | "Lane" | "Int" | "Float")
}

/// The answer for a type of which only `bounds` are known, when they do not
/// list the trait.
pub fn by_bounds(db: &mut Db, env: Env, def: DefId, args: List<Arg>, bounds: Bounds, ty: TyId) -> Answer {
    match db.core_name(def) {
        // Whatever is not said to be linear can be discarded, and so can what
        // is copied (spec 10.3.5, 10.3.9).
        Some("Discard") => {
            let copy = db.core_def("Copy");
            let copies = copy.is_some_and(|copy| solve(db, env, copy, List::EMPTY, ty) != Answer::No);
            Answer::from_truth(Some(!bounds.linear || copies))
        }
        // The identity, which every type has.
        Some("From") => from(db, env, def, args, ty).unwrap_or(Answer::No),
        _ if matches!(db.types.kind(ty), TyKind::Call { .. }) => Answer::Unknown,
        _ => Answer::No,
    }
}

/// The answer of the rule for the trait `def`. `None` when it has none, or
/// leaves the type to its impls.
pub fn solve_by_rule(db: &mut Db, env: Env, def: DefId, args: List<Arg>, ty: TyId) -> Option<Answer> {
    match db.core_name(def)? {
        "Copy" => copy(db, env, def, ty),
        "Discard" => Some(Answer::from_truth(discard(db, env, def, ty))),
        "Bits" => Some(Answer::from_truth(
            bits(db, env, def, ty, &mut HashMap::default()).map(|extent| extent.is_some()),
        )),
        "Send" => threads(db, env, def, ty, true),
        "Sync" => threads(db, env, def, ty, false),
        "Clone" => match db.types.kind(ty) {
            TyKind::Closure { .. } => Some(Answer::from_truth(captured(db, env, def, ty))),
            _ => None,
        },
        name @ ("Call" | "CallMut" | "CallOnce") => match db.types.kind(ty) {
            TyKind::Closure { id, args: own } => {
                let asked = CallKind::of_trait(name);
                let kind = db.closures[id.0 as usize].kind;
                db.solver.guessed |= kind.is_none() && (asked != CallKind::CallOnce);
                let (params, _) = closures::signature(db, env, id, own);
                let own = traits::call_args(db, params);
                Some(match (Match::new(&mut db.types).args(args, own), kind) {
                    (Fit::No, _) => Answer::No,
                    (_, Some(kind)) if kind > asked => Answer::No,
                    _ => Answer::builtin(own),
                })
            }
            TyKind::Fn { params, .. } => {
                let own = traits::call_args(db, params);
                Some(match Match::new(&mut db.types).args(args, own) {
                    Fit::No => Answer::No,
                    _ => Answer::builtin(own),
                })
            }
            _ => None,
        },
        "From" => from(db, env, def, args, ty),
        _ => None,
    }
}

/// The types that a value of the type `ty` holds in itself, in order.
pub fn held_by_value(db: &mut Db, env: Env, ty: TyId) -> Vec<TyId> {
    let kind = db.types.kind(ty);
    match kind {
        TyKind::Named { def, args } => traits::field_tys(db, env, def, args),
        TyKind::Optional(of) | TyKind::Array(of, _) | TyKind::Slice(of) | TyKind::Simd(of, _) => vec![of],
        TyKind::View { of, .. } => vec![of],
        TyKind::Closure { .. } => closures::held(db, env, ty).unwrap_or_default(),
        TyKind::Record { fields, .. } => db.types.list(fields).iter().map(|&(_, ty)| ty).collect(),
        _ => Vec::new(),
    }
}

/// The bits a field of the type `ty` takes in a packed struct (spec 5.8.2).
/// `None` when it cannot be one.
pub fn packed_width(db: &mut Db, ty: TyId) -> Option<u32> {
    match db.types.kind(ty) {
        TyKind::Bool => Some(1),
        TyKind::Int { bits, .. } => Some(bits.into()),
        TyKind::Size { .. } => Some((POINTER_BYTES * 8) as u32),
        TyKind::Named { def, .. } => {
            let fields = db.fields(def);
            match (db.def(def).kind, fields.backing) {
                (DefKind::Struct, backing) => packed_width(db, backing?),
                (DefKind::Union, backing) if values::is_plain_tag(db, def) => match backing {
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

/// Spec 10.3.3. A declared struct or tagged union is left to its impl.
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
        | TyKind::Simd(..) => Some(true),
        TyKind::Ref { mutable, .. } => Some(!mutable),
        TyKind::Str | TyKind::Any { .. } | TyKind::View { .. } => Some(false),
        TyKind::Optional(_) | TyKind::Array(..) | TyKind::Slice(_) | TyKind::Record { .. } => {
            all_held(db, env, def, ty)
        }
        TyKind::Named { def: named, .. } => {
            let fields = db.fields(named);
            let is_struct = db.def(named).kind == DefKind::Struct;
            match db.def(named).kind {
                _ if values::is_plain_tag(db, named) => Some(true),
                _ if is_struct && fields.backing.is_some() => Some(true),
                _ if fields.raw && !fields.linear => all_held(db, env, def, ty),
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(Answer::from_truth(truth))
}

/// Spec 10.3.5: whether a value can end where nothing is said about it.
fn discard(db: &mut Db, env: Env, def: DefId, ty: TyId) -> Option<bool> {
    match db.types.kind(ty) {
        TyKind::Named { def: named, .. } => {
            if let Some(copy) = db.core_def("Copy")
                && solve(db, env, copy, List::EMPTY, ty) != Answer::No
            {
                return Some(true);
            }
            let fields = db.fields(named);
            if fields.linear {
                return Some(false);
            }
            if let Some(drop) = db.core_def("Drop")
                && traits::impl_for(db, drop, named).is_some()
            {
                return from_impls(db, env, drop, List::EMPTY, ty).truth();
            }
            if fields.raw {
                return Some(false);
            }
            all_held(db, env, def, ty)
        }
        TyKind::Optional(_) | TyKind::Array(..) | TyKind::Slice(_) | TyKind::Record { .. } => {
            all_held(db, env, def, ty)
        }
        TyKind::Closure { .. } => captured(db, env, def, ty),
        TyKind::Error(_) => None,
        _ => Some(true),
    }
}

/// What `Bits` needs to know of the types that make up another.
#[derive(Clone, Copy)]
struct Extent {
    /// In bytes. When it is not `exact`, the size is some multiple of `align`.
    size: u64,
    /// `None` when it follows an argument.
    align: Option<u64>,
    exact: bool,
}

impl Extent {
    fn of(size: u64, align: u64) -> Extent {
        Extent { size, align: Some(align), exact: true }
    }

    const UNKNOWN: Extent = Extent { size: 0, align: None, exact: false };
}

/// Spec 10.17.9 and 5.8.5: whether every pattern of a type's bytes is a value
/// of it. `Some(None)` when not, or when an argument may decide that. This
/// asks less than `layout`, which has no answer for a type with parameters.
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

/// How many types may make up one before it is taken to have no end.
const MOST_PARTS: usize = 4096;

/// The answers of `bits` so far, `None` for one being worked out.
type Extents = HashMap<TyId, Option<Option<Extent>>>;

fn extent_of(db: &mut Db, env: Env, def: DefId, ty: TyId, seen: &mut Extents) -> Option<Option<Extent>> {
    let whole = |bytes: u64| Some(Some(Extent::of(bytes, bytes)));
    let known = |db: &Db, value: ValueId| {
        let value = db.types.value(value).as_constant();
        value.and_then(|value| u64::try_from(value).ok())
    };
    let kind = db.types.kind(ty);
    let mut repr = Repr::default();
    let parts = match kind {
        TyKind::Int { bits, .. } if matches!(bits, 8 | 16 | 32 | 64) => return whole(u64::from(bits) / 8),
        TyKind::Size { .. } => return whole(POINTER_BYTES),
        TyKind::Float { bits } => return whole(u64::from(bits) / 8),
        TyKind::Array(elem, len) => {
            let Some(elem) = bits(db, env, def, elem, seen)? else { return Some(None) };
            return Some(Some(match known(db, len) {
                Some(len) => Extent { size: elem.size.saturating_mul(len), ..elem },
                None => Extent { size: 0, exact: false, ..elem },
            }));
        }
        TyKind::Simd(elem, lanes) => {
            let Some(elem) = bits(db, env, def, elem, seen)? else { return Some(None) };
            return Some(Some(match known(db, lanes) {
                Some(lanes) if elem.exact => {
                    let size = elem.size.saturating_mul(lanes);
                    Extent::of(size, size.clamp(1, 64))
                }
                _ => Extent::UNKNOWN,
            }));
        }
        TyKind::Named { def: named, args } if db.def(named).kind == DefKind::Struct => {
            let fields = db.fields(named);
            if let Some(backing) = fields.backing {
                // A bit field may have any width, but must be an integer.
                for field in held_by_value(db, env, ty) {
                    let is_int = matches!(db.types.kind(field), TyKind::Int { .. } | TyKind::Size { .. });
                    if !is_int && bits(db, env, def, field, seen)?.is_none() {
                        return Some(None);
                    }
                }
                return bits(db, env, def, backing, seen);
            }
            repr = fields.repr;
            if let Some(align) = repr.align
                && let Arg::Value(align) = Subst::of(named, args).arg(db, env, Arg::Value(align))
            {
                repr.align = Some(align);
            }
            held_by_value(db, env, ty)
        }
        TyKind::Record { union: false, .. } => held_by_value(db, env, ty),
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Opaque { .. } | TyKind::Call { .. } => {
            let known = solve(db, env, def, List::EMPTY, ty).truth()?;
            return Some(known.then_some(Extent::UNKNOWN));
        }
        TyKind::Error(_) | TyKind::Var { .. } => return None,
        _ => return Some(None),
    };
    let mut held = Vec::with_capacity(parts.len());
    for part in parts {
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
    if let (&[part], 1) = (held.as_slice(), raised) {
        return Some(Some(part));
    }
    let (mut size, mut align) = (0u64, raised);
    for part in &held {
        let Some(part_align) = part.align else { return Some(None) };
        // Only in C's order can there be a gap before a field.
        if repr.c && !size.is_multiple_of(part_align) {
            return Some(None);
        }
        size = size.saturating_add(part.size);
        align = align.max(part_align);
    }
    // A size that is not known is still a multiple of the field's alignment.
    let fills = |part: &Extent| part.exact || part.align.is_some_and(|own| own >= align);
    let is_full = held.iter().all(fills) && size.is_multiple_of(align);
    Some(is_full.then_some(Extent {
        size,
        align: Some(align),
        exact: held.iter().all(|part| part.exact),
    }))
}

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
        TyKind::Named { def: named, .. } => {
            let written = db.impl_table().of_trait.contains_key(&(def, Head::Named(named)));
            if written {
                return None;
            }
            all_held(db, env, def, ty)
        }
        TyKind::Optional(_) | TyKind::Array(..) | TyKind::Slice(_) | TyKind::Record { .. } | TyKind::View { .. } => {
            all_held(db, env, def, ty)
        }
        TyKind::Closure { .. } => captured(db, env, def, ty),
        TyKind::Error(_) => None,
        _ => Some(true),
    };
    Some(Answer::from_truth(truth))
}

/// The conversions every type has: from itself, and, for an anonymous union,
/// from one with some of its variants. A written impl may fit as well, so
/// these are the answer only when the argument is one of them for certain.
fn from(db: &mut Db, env: Env, def: DefId, args: List<Arg>, ty: TyId) -> Option<Answer> {
    let &[Arg::Ty(source)] = db.types.list(args) else { return None };
    let own = db.types.list_of(&[Arg::Ty(ty)]);
    match Match::new(&mut db.types).ty(source, ty) {
        Fit::Yes => return Some(Answer::builtin(own)),
        Fit::Maybe => {
            return Some(match from_impls(db, env, def, args, ty) {
                Answer::No => Answer::builtin(own),
                _ => Answer::Unknown,
            });
        }
        Fit::No => {}
    }
    widens(db, source, ty).then(|| Answer::builtin(args))
}

/// Whether the anonymous union `to` has every variant of the anonymous union
/// `from`, with the same payload (spec 9.6.9).
fn widens(db: &mut Db, from: TyId, to: TyId) -> bool {
    let (TyKind::Record { union: true, fields: from }, TyKind::Record { union: true, fields: to }) =
        (db.types.kind(from), db.types.kind(to))
    else {
        return false;
    };
    let to = db.types.list(to).to_vec();
    let from = db.types.list(from).to_vec();
    from.into_iter().all(|(name, payload)| {
        let own = to.iter().find(|(other, _)| *other == name);
        own.is_some_and(|&(_, own)| db.types.erase(own) == db.types.erase(payload))
    })
}
