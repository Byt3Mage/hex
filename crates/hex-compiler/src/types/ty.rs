//! The representation of types. Each distinct type is a `TyKind` stored once
//! in `Types` and named by a `TyId`, so two types are equal exactly when their
//! ids are, and reading one never allocates. The lists a type holds are
//! `List`s into arenas of `Types`, which store each distinct list once.
//!
//! Origins are part of a type. What ignores them, as trait selection does
//! (spec 10.13.3), compares types with their origins erased (`Types::erase`).
//!
//! # How to add a kind of type
//!
//! Add the variant to `TyKind`, with its parts in `Types::each_part` and
//! `fold_kind`. Every other place that must decide about it is a `match`
//! that the compiler then rejects.

use std::{cmp::Ordering, hash::Hash};

use hex_syntax::{fx::HashMap, list::List, stack, symbol::Symbol};

use super::{
    intern::{Interner, Lists},
    sets,
    value::{Atom, Call, Place, Value},
};
use crate::{diagnostics::Reported, resolve::DefId};

macro_rules! type_ids {
    ($($(#[$meta:meta])* $id:ident,)*) => {
        $(
            $(#[$meta])*
            #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
            pub struct $id(u32);
        )*
    };
}

type_ids! {
    TyId,
    ValueId,
    TraitRefId,
}

/// The value that a `type` has at compile time.
impl TyId {
    pub fn to_bits(self) -> u64 {
        self.0.into()
    }

    /// The type that `bits` are of, which `to_bits` gave.
    pub fn from_bits(bits: u64) -> TyId {
        TyId(bits as u32)
    }
}

/// A closure of some body. Its signature and what it captures are in
/// `Db::closures`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ClosureId(pub u32);

/// What is known of a type that inference has not found yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VarClass {
    Any,
    /// An integer literal's.
    Int,
    /// A float literal's.
    Float,
}

/// A parameter known at compile time, numbered as in `Res::Generic`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GenericId {
    pub owner: DefId,
    pub index: u32,
}

impl GenericId {
    /// The index of `Self` in a trait, which stands for the type that
    /// implements it.
    pub const SELF: u32 = u32::MAX;

    pub fn self_of(owner: DefId) -> GenericId {
        GenericId { owner, index: GenericId::SELF }
    }
}

/// The name of a field: `x`, or the `0` of a tuple.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Field {
    Named(Symbol),
    Index(u32),
}

/// An argument for a parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Arg {
    Ty(TyId),
    Value(ValueId),
    Origin(Origin),
}

impl Arg {
    /// The type that it is, if it is one.
    pub fn as_ty(self) -> Option<TyId> {
        match self {
            Arg::Ty(ty) => Some(ty),
            _ => None,
        }
    }
}

/// A set of places a type may borrow from, sorted. `'static` is in it only
/// alone, since every origin holds it (spec 10.10.1).
pub type Origin = List<OriginPart>;

/// A part of an origin.
///
/// Those that belong to the parameters of a signature have a `depth`: how
/// many function types are between the origin and the signature. It is 0 for
/// the innermost signature around the origin.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OriginPart {
    /// Not known here. It is only ever alone.
    Erased,
    Static,
    Generic(GenericId),
    /// The `index`th unwritten origin in the type of the parameter `param`.
    Fresh {
        depth: u32,
        param: u32,
        index: u32,
    },
    /// The field at `path`, which is never empty, of what the parameter
    /// `param` refers to. `'x` alone is the origins in the type of `x`.
    Place {
        depth: u32,
        param: u32,
        path: List<Field>,
    },
    /// One in an argument for a type parameter, by its place among those of the
    /// instance that is checked. Nothing is known of it (spec 10.15.2).
    Hidden(u32),
    /// A variable of the borrow check of one body, by its number there.
    Region(u32),
    /// The one at `index` among those in the arguments of a call that is inside `depth` - 1
    /// others, as compile-time code carries it (`types::given`).
    Given {
        depth: u32,
        index: u32,
    },
}

/// What stands before `fn`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FnMarks {
    pub is_unsafe: bool,
    /// The calling convention, as the `C` of `extern "C"`.
    pub abi: Option<Symbol>,
}

/// A trait with its arguments, as `Add(f32, Output = f32)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TraitRef {
    pub def: DefId,
    pub args: List<Arg>,
    /// The constants it fixes, in the order written.
    pub fixed: List<(DefId, Arg)>,
    /// It is written as a function type, as in `type(fn(x: &A): &'x B)`. Like
    /// one, it has parameters of its own, which origins in it may name.
    pub is_signature: bool,
}

/// What `type(...)` holds, or what a declared bound says.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Bounds {
    pub traits: List<TraitRefId>,
    /// The origin the type outlives; empty for none.
    pub outlives: Origin,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TyKind {
    Bool,
    Char,
    Void,
    Never,
    Str,
    /// The type of module values.
    Module,
    /// `iN` or `uN`.
    Int {
        signed: bool,
        bits: u8,
    },
    /// `isize` or `usize`.
    Size {
        signed: bool,
    },
    Float {
        bits: u8,
    },
    Ref {
        mutable: bool,
        origin: Origin,
        to: TyId,
    },
    Raw {
        mutable: bool,
        to: TyId,
    },
    /// `*own T`.
    Own(TyId),
    Array(TyId, ValueId),
    Slice(TyId),
    Simd(TyId, ValueId),
    /// `base is set`, the values of `base`, an integer type or `char`, that are in `set`.
    /// `Types::pattern` makes one.
    Pattern {
        base: TyId,
        set: List<sets::Range>,
    },
    Fn {
        marks: FnMarks,
        params: List<TyId>,
        ret: TyId,
    },
    /// A declared struct or union, `?T` and `T!E` among them, or a foreign
    /// type.
    Named {
        def: DefId,
        args: List<Arg>,
    },
    /// An anonymous struct or union, tuples included.
    Record {
        union: bool,
        fields: List<(Field, TyId)>,
    },
    /// `any(...)`, its traits sorted by path, each once.
    Any {
        traits: List<TraitRefId>,
        origin: Origin,
    },
    /// `type` or `type(...)`.
    Type(Bounds),
    Param(GenericId),
    /// The associated type `item` of `of`'s impl of `item`'s trait with the
    /// arguments `trait_args`, where the impl is not known.
    Assoc {
        of: TyId,
        trait_args: List<Arg>,
        item: DefId,
        args: List<Arg>,
    },
    /// The `index`th `some(...)` in the result type of `def`.
    Opaque {
        def: DefId,
        index: u32,
        args: List<Arg>,
    },
    /// A type function, or a constant that is a computed type, which is not
    /// run yet.
    Call {
        def: DefId,
        args: List<Arg>,
    },
    /// The type of a closure, with the arguments for the parameters of the
    /// function around it (`Db::member_args`).
    Closure {
        id: ClosureId,
        args: List<Arg>,
    },
    /// The type that a declared function has for itself (spec 10.14.11), with
    /// the arguments for its parameters and those of what it is a member of.
    FnDef {
        def: DefId,
        args: List<Arg>,
    },
    /// The last argument of a closure's type or of a `some(...)` in the borrow
    /// check: the origins that it has beside those of its arguments. See
    /// `types::carried`.
    Carried(List<Arg>),
    /// A type not known yet, while a body is inferred. No type outside the
    /// inference of one body holds any.
    Var {
        id: u32,
        class: VarClass,
    },
    /// Stands in for a type with an error, which is reported.
    Error(Reported),
}

impl TraitRef {
    /// `def` with `args`, which fixes nothing.
    pub fn new(def: DefId, args: List<Arg>) -> TraitRef {
        TraitRef { def, args, fixed: List::EMPTY, is_signature: false }
    }
}

impl OriginPart {
    /// The `param` of the unwritten origins in an impl's header. They are the
    /// header's own, and no signature's.
    pub const HEADER: u32 = u32::MAX;
}

/// A type the arenas keep lists of.
pub trait Listed: Copy + Eq + Hash {
    fn lists(all: &AllLists) -> &Lists<Self>;
    fn lists_mut(all: &mut AllLists) -> &mut Lists<Self>;
}

macro_rules! listed {
    ($($ty:ty => $field:ident,)*) => {
        /// The arenas of every kind of list.
        #[derive(Default)]
        pub struct AllLists {
            $($field: Lists<$ty>,)*
        }

        $(
            impl Listed for $ty {
                fn lists(all: &AllLists) -> &Lists<Self> {
                    &all.$field
                }

                fn lists_mut(all: &mut AllLists) -> &mut Lists<Self> {
                    &mut all.$field
                }
            }
        )*
    };
}

listed! {
    TyId => tys,
    Arg => args,
    (Field, TyId) => fields,
    sets::Range => ranges,
    (Symbol, i128) => variants,
    TraitRefId => trait_refs,
    (DefId, Arg) => fixed,
    OriginPart => origin_parts,
    Field => names,
    List<Field> => paths,
    u32 => places,
}

/// What a type holds, at any depth.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Holds {
    params: bool,
    vars: bool,
    closures: bool,
    /// A type that is not known, or only once something else is.
    open: bool,
    error: bool,
    /// An origin that is not erased.
    origins: bool,
    /// An `OriginPart::Region`.
    regions: bool,
    /// Where `carried::liven` puts an origin.
    slots: bool,
    /// A `some(...)`.
    opaques: bool,
    /// A type or a value that a function gives.
    calls: bool,
    /// An `OriginPart::Given`.
    given: bool,
}

/// Every type, value, trait reference, and list made so far.
pub struct Types {
    kinds: Interner<TyKind>,
    /// What each type holds, by its id.
    holds: Vec<Holds>,
    values: Interner<Value>,
    trait_refs: Interner<TraitRef>,
    lists: AllLists,
    /// The types that `erase` changed, with what it made of them.
    erased_tys: HashMap<TyId, TyId>,
    /// Pairs of arguments that one parameter of an impl was matched with, in the
    /// borrow check, whose origins must be the same.
    pub equal: Vec<(Arg, Arg)>,
    pub erased: Origin,
    pub statics: Origin,
}

impl Default for Types {
    fn default() -> Types {
        let mut types = Types {
            kinds: Interner::default(),
            holds: Vec::new(),
            values: Interner::default(),
            trait_refs: Interner::default(),
            lists: AllLists::default(),
            erased_tys: HashMap::default(),
            equal: Vec::new(),
            erased: List::EMPTY,
            statics: List::EMPTY,
        };
        types.erased = types.list_of(&[OriginPart::Erased]);
        types.statics = types.list_of(&[OriginPart::Static]);
        types
    }
}

impl Types {
    pub fn intern(&mut self, kind: TyKind) -> TyId {
        let id = self.kinds.intern(kind);
        if (id as usize) == self.holds.len() {
            let is_open = matches!(
                kind,
                TyKind::Param(_) | TyKind::Var { .. } | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Error(_)
            );
            let mut holds = Holds {
                open: is_open,
                params: matches!(kind, TyKind::Param(_)),
                vars: matches!(kind, TyKind::Var { .. }),
                closures: matches!(kind, TyKind::Closure { .. }),
                error: matches!(kind, TyKind::Error(_)),
                origins: matches!(kind, TyKind::Carried(_)),
                regions: false,
                slots: matches!(kind, TyKind::Closure { .. } | TyKind::Opaque { .. }),
                opaques: matches!(kind, TyKind::Opaque { .. }),
                calls: matches!(kind, TyKind::Call { .. }),
                given: false,
            };
            self.each_part(kind, &mut |part| {
                let part = self.holds_of(part);
                holds.params |= part.params;
                holds.vars |= part.vars;
                holds.closures |= part.closures;
                holds.open |= part.open;
                holds.error |= part.error;
                holds.origins |= part.origins;
                holds.regions |= part.regions;
                holds.slots |= part.slots;
                holds.opaques |= part.opaques;
                holds.calls |= part.calls;
                holds.given |= part.given;
            });
            self.holds.push(holds);
        }
        TyId(id)
    }

    #[inline]
    fn holds_of(&self, arg: Arg) -> Holds {
        match arg {
            Arg::Ty(ty) => self.holds[ty.0 as usize],
            Arg::Value(value) => self.value_holds(self.value(value)),
            Arg::Origin(origin) => Holds {
                params: self
                    .list(origin)
                    .iter()
                    .any(|part| matches!(part, OriginPart::Generic(_))),
                origins: origin != self.erased,
                regions: self
                    .list(origin)
                    .iter()
                    .any(|part| matches!(part, OriginPart::Region(_))),
                slots: origin == self.erased,
                given: self
                    .list(origin)
                    .iter()
                    .any(|part| matches!(part, OriginPart::Given { .. })),
                ..Holds::default()
            },
        }
    }

    fn value_holds(&self, value: &Value) -> Holds {
        let is_open = !value.is_known();
        let mut holds = Holds { open: is_open, params: is_open, ..Holds::default() };
        if is_open {
            value.each_atom(&mut |atom| match atom {
                Atom::Var(_) => holds.vars = true,
                Atom::Call(call) => {
                    for &arg in self.list(call.args) {
                        let part = self.holds_of(arg);
                        holds.vars |= part.vars;
                        holds.closures |= part.closures;
                        holds.error |= part.error;
                        holds.opaques |= part.opaques;
                        holds.calls |= part.calls;
                    }
                    holds.calls = true;
                }
                _ => {}
            });
        }
        holds
    }

    #[inline]
    pub fn kind(&self, ty: TyId) -> TyKind {
        *self.kinds.get(ty.0)
    }

    pub fn error(&mut self, reported: Reported) -> TyId {
        self.intern(TyKind::Error(reported))
    }

    /// The proof that an error was reported, for a type that holds one.
    pub fn error_in(&self, ty: TyId) -> Option<Reported> {
        if !self.holds[ty.0 as usize].error {
            return None;
        }
        if let TyKind::Error(reported) = self.kind(ty) {
            return Some(reported);
        }
        let mut found = None;
        self.each_ty_part(self.kind(ty), &mut |part| found = found.or_else(|| self.error_in(part)));
        found
    }

    pub fn has_error(&self, arg: Arg) -> bool {
        self.holds_of(arg).error
    }

    /// Whether a parameter known at compile time is in `arg`.
    pub fn has_params(&self, arg: Arg) -> bool {
        self.holds_of(arg).params
    }

    /// Whether an origin that is not erased is in `arg`.
    pub fn has_origins(&self, arg: Arg) -> bool {
        self.holds_of(arg).origins
    }

    /// Whether an origin that compile-time code carries is in `arg`.
    pub fn has_given(&self, arg: Arg) -> bool {
        self.holds_of(arg).given
    }

    /// Whether a variable of the borrow check is in `arg`.
    pub fn has_regions(&self, arg: Arg) -> bool {
        self.holds_of(arg).regions
    }

    /// Whether `carried::liven` changes `arg`.
    pub fn has_slots(&self, arg: Arg) -> bool {
        self.holds_of(arg).slots
    }

    /// Whether a `some(...)` is in `arg`.
    pub fn has_opaques(&self, arg: Arg) -> bool {
        self.holds_of(arg).opaques
    }

    /// Whether a call is in `arg`, which gives a type or a value.
    pub fn has_calls(&self, arg: Arg) -> bool {
        self.holds_of(arg).calls
    }

    /// Whether code can see all of `args`, which a call in a type is run with then: they
    /// have no parameters, but for origins, and nothing that is not found yet or is kept
    /// from this code, as the type behind a `some(...)` is.
    pub fn are_known(&self, args: List<Arg>) -> bool {
        let is_hidden = |arg| self.has_closures(arg) || self.has_opaques(arg);
        self.are_closed(args) && !self.list(args).iter().any(|&arg| is_hidden(arg))
    }

    /// The same for an instance that is built, which nothing is kept from.
    pub fn are_closed(&self, args: List<Arg>) -> bool {
        self.list(args).iter().all(|&arg| {
            let mut has_param = false;
            self.each_param_in(arg, &mut |_| has_param = true);
            !has_param && !self.has_vars(arg)
        })
    }

    /// Calls `f` with each parameter that `value` names, also in the arguments of a call.
    pub fn each_param_of(&self, value: ValueId, f: &mut dyn FnMut(GenericId)) {
        self.value(value).each_atom(&mut |atom| match atom {
            Atom::Param(param) => f(*param),
            Atom::Call(call) => self.list(call.args).iter().for_each(|&arg| self.each_param_in(arg, f)),
            _ => {}
        });
    }

    /// Calls `f` with each type and value parameter in `arg`.
    pub fn each_param_in(&self, arg: Arg, f: &mut dyn FnMut(GenericId)) {
        if !self.has_params(arg) {
            return;
        }
        match arg {
            Arg::Ty(ty) => match self.kind(ty) {
                TyKind::Param(param) => f(param),
                kind => self.each_part(kind, &mut |part| self.each_param_in(part, f)),
            },
            Arg::Value(value) => self.each_param_of(value, f),
            Arg::Origin(_) => {}
        }
    }

    /// Whether a type or value not known yet is in `arg`.
    pub fn has_vars(&self, arg: Arg) -> bool {
        self.holds_of(arg).vars
    }

    /// Whether a closure type is in `arg`, whose traits are known only once
    /// its captures are.
    pub fn has_closures(&self, arg: Arg) -> bool {
        self.holds_of(arg).closures
    }

    /// Whether what `arg` is may still be found out, so that it could turn out
    /// to be another type or value.
    pub fn is_open(&self, arg: Arg) -> bool {
        self.holds_of(arg).open
    }

    #[inline]
    pub fn value(&self, id: ValueId) -> &Value {
        self.values.get(id.0)
    }

    pub fn intern_value(&mut self, value: Value) -> ValueId {
        ValueId(self.values.intern(value))
    }

    #[inline]
    pub fn trait_ref(&self, id: TraitRefId) -> TraitRef {
        *self.trait_refs.get(id.0)
    }

    pub fn intern_trait_ref(&mut self, trait_ref: TraitRef) -> TraitRefId {
        TraitRefId(self.trait_refs.intern(trait_ref))
    }

    #[inline]
    pub fn list<T: Listed>(&self, list: List<T>) -> &[T] {
        let (start, len) = list.parts();
        T::lists(&self.lists).get(start, len)
    }

    /// The element of `list` at `index`.
    #[inline]
    pub fn at<T: Listed>(&self, list: List<T>, index: usize) -> T {
        self.list(list)[index]
    }

    pub fn list_of<T: Listed>(&mut self, values: &[T]) -> List<T> {
        List::from_parts(T::lists_mut(&mut self.lists).intern(values))
    }

    /// Every origin in `args`, as one.
    pub fn origins_in(&mut self, args: List<Arg>) -> Origin {
        let mut parts = Vec::new();
        for index in 0..args.len() {
            self.collect_origins(self.at(args, index), &mut parts);
        }
        match parts.is_empty() {
            true => self.statics,
            false => self.origin(parts),
        }
    }

    /// The length of the array `ty`, when it is known.
    pub fn array_len(&self, ty: TyId) -> Option<u32> {
        let TyKind::Array(_, len) = self.kind(ty) else { return None };
        self.value(len).as_constant().and_then(|len| u32::try_from(len).ok())
    }

    /// Every part of the origins in `ty`.
    pub fn lists_origins(&self, ty: TyId) -> Vec<OriginPart> {
        let mut parts = Vec::new();
        self.collect_origins(Arg::Ty(ty), &mut parts);
        parts
    }

    /// `ty` with the region that `f` gives in place of each.
    pub fn rename_regions(&mut self, ty: TyId, f: &dyn Fn(u32) -> u32) -> TyId {
        Rename { types: self, f }.fold_ty(ty)
    }

    fn collect_origins(&self, arg: Arg, out: &mut Vec<OriginPart>) {
        match arg {
            Arg::Origin(origin) => out.extend_from_slice(self.list(origin)),
            Arg::Ty(ty) if self.has_origins(arg) => {
                self.each_part(self.kind(ty), &mut |part| self.collect_origins(part, out));
            }
            _ => {}
        }
    }

    /// The origin holding `parts`, in its one form.
    pub fn origin(&mut self, mut parts: Vec<OriginPart>) -> Origin {
        if parts.contains(&OriginPart::Erased) {
            return self.erased;
        }
        parts.sort_by(|&a, &b| self.origin_order(a, b));
        parts.dedup();
        if parts.len() > 1 {
            parts.retain(|part| *part != OriginPart::Static);
        }
        self.list_of(&parts)
    }

    /// The order of the parts of an origin.
    fn origin_order(&self, a: OriginPart, b: OriginPart) -> Ordering {
        let key = |part| match part {
            OriginPart::Erased => (0, 0, 0, 0),
            OriginPart::Static => (1, 0, 0, 0),
            OriginPart::Generic(id) => (2, id.owner.index() as u32, id.index, 0),
            OriginPart::Fresh { depth, param, index } => (3, depth, param, index),
            OriginPart::Place { depth, param, .. } => (4, depth, param, 0),
            OriginPart::Hidden(index) => (5, index, 0, 0),
            OriginPart::Region(region) => (6, region, 0, 0),
            OriginPart::Given { depth, index } => (7, depth, index, 0),
        };
        key(a).cmp(&key(b)).then_with(|| match (a, b) {
            (OriginPart::Place { path: a, .. }, OriginPart::Place { path: b, .. }) => self.list(a).cmp(self.list(b)),
            _ => Ordering::Equal,
        })
    }

    /// The arguments of a closure's type or of a `some(...)`, without the one
    /// that the borrow check adds.
    pub fn without_carried(&mut self, args: List<Arg>) -> List<Arg> {
        match self.list(args).split_last() {
            Some((&Arg::Ty(last), own)) if matches!(self.kind(last), TyKind::Carried(_)) => {
                let own = own.to_vec();
                self.list_of(&own)
            }
            _ => args,
        }
    }

    /// The origins that the borrow check adds to `args`.
    pub fn carried(&self, args: List<Arg>) -> Option<List<Arg>> {
        match self.list(args).last() {
            Some(&Arg::Ty(last)) if let TyKind::Carried(origins) = self.kind(last) => Some(origins),
            _ => None,
        }
    }

    /// The type with every origin in it erased, but for those that name a
    /// parameter of a function type inside it (spec 10.15.1).
    pub fn erase(&mut self, ty: TyId) -> TyId {
        Erase { types: self, inside: 0 }.fold_ty(ty)
    }

    pub fn erase_arg(&mut self, arg: Arg) -> Arg {
        Erase { types: self, inside: 0 }.fold_arg(arg)
    }

    /// `trait_ref` for one call through it: an origin of a parameter of its
    /// own is erased, since each call has another there.
    pub fn called(&mut self, trait_ref: TraitRef) -> TraitRef {
        self.called_with(trait_ref, self.erased)
    }

    /// `trait_ref` for one call through it, with `with` for each origin of a
    /// parameter of its own.
    pub fn called_with(&mut self, trait_ref: TraitRef, with: Origin) -> TraitRef {
        if !trait_ref.is_signature {
            return trait_ref;
        }
        let whole = TraitRef { is_signature: false, ..trait_ref };
        Called { types: self, inside: 0, with }.fold_trait_ref(whole)
    }

    /// The type as seen from inside `by` more function types.
    pub fn shift(&mut self, ty: TyId, by: u32) -> TyId {
        Shift { types: self, by, inside: 0 }.fold_ty(ty)
    }

    pub fn shift_origin(&mut self, origin: Origin, by: u32) -> Origin {
        Shift { types: self, by, inside: 0 }.fold_origin(origin)
    }

    /// Calls `f` with each part of a type.
    pub fn each_part(&self, kind: TyKind, f: &mut impl FnMut(Arg)) {
        match kind {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Void
            | TyKind::Never
            | TyKind::Str
            | TyKind::Module
            | TyKind::Int { .. }
            | TyKind::Size { .. }
            | TyKind::Float { .. }
            | TyKind::Param(_)
            | TyKind::Var { .. }
            | TyKind::Error(_) => {}
            TyKind::Ref { mutable: _, origin, to } => {
                f(Arg::Origin(origin));
                f(Arg::Ty(to));
            }
            TyKind::Raw { mutable: _, to: part } | TyKind::Own(part) | TyKind::Slice(part) => f(Arg::Ty(part)),
            TyKind::Array(elem, len) | TyKind::Simd(elem, len) => {
                f(Arg::Ty(elem));
                f(Arg::Value(len));
            }
            TyKind::Pattern { base, set } => {
                f(Arg::Ty(base));
                for &(start, end) in self.list(set) {
                    f(Arg::Value(start));
                    f(Arg::Value(end));
                }
            }
            TyKind::Fn { marks: _, params, ret } => {
                self.list(params).iter().for_each(|&ty| f(Arg::Ty(ty)));
                f(Arg::Ty(ret));
            }
            TyKind::Named { def: _, args }
            | TyKind::Opaque { args, .. }
            | TyKind::Call { def: _, args }
            | TyKind::Closure { id: _, args }
            | TyKind::FnDef { def: _, args }
            | TyKind::Carried(args) => {
                self.list(args).iter().for_each(|&arg| f(arg));
            }
            TyKind::Record { union: _, fields } => self.list(fields).iter().for_each(|&(_, ty)| f(Arg::Ty(ty))),
            TyKind::Any { traits, origin } => {
                self.each_trait_part(traits, f);
                f(Arg::Origin(origin));
            }
            TyKind::Type(bounds) => {
                self.each_trait_part(bounds.traits, f);
                if !bounds.outlives.is_empty() {
                    f(Arg::Origin(bounds.outlives));
                }
            }
            TyKind::Assoc { of, trait_args, item: _, args } => {
                f(Arg::Ty(of));
                self.list(trait_args).iter().for_each(|&arg| f(arg));
                self.list(args).iter().for_each(|&arg| f(arg));
            }
        }
    }

    /// Calls `f` with each type that `kind` is made of, and with those that a value in it
    /// is computed from, as the `T` in `[u8; sizeof(T)]`.
    pub fn each_ty_part(&self, kind: TyKind, f: &mut dyn FnMut(TyId)) {
        self.each_part(kind, &mut |part| self.each_ty_of(part, f));
    }

    fn each_ty_of(&self, arg: Arg, f: &mut dyn FnMut(TyId)) {
        match arg {
            Arg::Ty(ty) => f(ty),
            Arg::Value(value) => self.value(value).each_atom(&mut |atom| {
                if let Atom::Call(call) = atom {
                    self.list(call.args).iter().for_each(|&arg| self.each_ty_of(arg, f));
                }
            }),
            Arg::Origin(_) => {}
        }
    }

    fn each_trait_part(&self, traits: List<TraitRefId>, f: &mut impl FnMut(Arg)) {
        for &id in self.list(traits) {
            let trait_ref = self.trait_ref(id);
            self.list(trait_ref.args).iter().for_each(|&arg| f(arg));
            self.list(trait_ref.fixed).iter().for_each(|&(_, arg)| f(arg));
        }
    }
}

/// A change made to every part of a type. Each method changes one kind of
/// part, and goes on inside a type through `fold_kind`.
pub trait Fold {
    fn types(&mut self) -> &mut Types;

    fn fold_ty(&mut self, ty: TyId) -> TyId;

    fn fold_value(&mut self, value: ValueId) -> ValueId {
        fold_calls(self, value)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin;

    /// Called with 1 before the parts of a function type, or of a trait
    /// written as one, and with -1 after them.
    fn enter(&mut self, _by: i32) {}

    fn fold_arg(&mut self, arg: Arg) -> Arg {
        match arg {
            Arg::Ty(ty) => Arg::Ty(self.fold_ty(ty)),
            Arg::Value(value) => Arg::Value(self.fold_value(value)),
            Arg::Origin(origin) => Arg::Origin(self.fold_origin(origin)),
        }
    }

    fn fold_trait_ref(&mut self, trait_ref: TraitRef) -> TraitRef {
        let inside = i32::from(trait_ref.is_signature);
        self.enter(inside);
        let args = fold_list(self, trait_ref.args, Self::fold_arg);
        let fixed = fold_list(self, trait_ref.fixed, |fold, (item, arg)| (item, fold.fold_arg(arg)));
        self.enter(-inside);
        TraitRef { args, fixed, ..trait_ref }
    }

    fn fold_bounds(&mut self, bounds: Bounds) -> Bounds {
        Bounds {
            traits: fold_traits(self, bounds.traits),
            outlives: match bounds.outlives.is_empty() {
                true => bounds.outlives,
                false => self.fold_origin(bounds.outlives),
            },
        }
    }
}

/// Changes the arguments of the calls in `value`, whose origins stay unknown.
pub fn fold_calls<F: Fold + ?Sized>(fold: &mut F, value: ValueId) -> ValueId {
    if !fold.types().has_calls(Arg::Value(value)) {
        return value;
    }
    let mut calls: Vec<(Call, Call)> = Vec::new();
    fold.types().value(value).clone().each_atom(&mut |atom| {
        if let Atom::Call(call) = atom {
            let args = fold_list(fold, call.args, |fold, arg| {
                let arg = fold.fold_arg(arg);
                fold.types().erase_arg(arg)
            });
            calls.push((*call, Call { args, ..*call }));
        }
    });
    let changed = fold.types().value(value).map(Place::default(), &mut |atom| match atom {
        Atom::Call(call) => {
            let (_, changed) = calls.iter().find(|(own, _)| own == call)?;
            Some(Value::call(*changed))
        }
        _ => None,
    });
    match changed {
        Ok(changed) => fold.types().intern_value(changed),
        Err(_) => value,
    }
}

/// Changes each element of `list`.
pub fn fold_list<T: Listed, F: Fold + ?Sized>(fold: &mut F, list: List<T>, change: impl Fn(&mut F, T) -> T) -> List<T> {
    let mark = T::lists_mut(&mut fold.types().lists).begin();
    for index in 0..list.len() {
        let value = fold.types().at(list, index);
        let value = change(fold, value);
        T::lists_mut(&mut fold.types().lists).push(value);
    }
    List::from_parts(T::lists_mut(&mut fold.types().lists).finish(mark))
}

fn fold_traits<F: Fold + ?Sized>(fold: &mut F, traits: List<TraitRefId>) -> List<TraitRefId> {
    fold_list(fold, traits, |fold, id| {
        let trait_ref = fold.types().trait_ref(id);
        let trait_ref = fold.fold_trait_ref(trait_ref);
        fold.types().intern_trait_ref(trait_ref)
    })
}

/// Changes each part of a type, and gives the type they make.
pub fn fold_kind(fold: &mut impl Fold, kind: TyKind) -> TyKind {
    stack::deep(|| match kind {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Void
        | TyKind::Never
        | TyKind::Str
        | TyKind::Module
        | TyKind::Int { .. }
        | TyKind::Size { .. }
        | TyKind::Float { .. }
        | TyKind::Param(_)
        | TyKind::Var { .. }
        | TyKind::Error(_) => kind,
        TyKind::Ref { mutable, origin, to } => TyKind::Ref {
            mutable,
            origin: fold.fold_origin(origin),
            to: fold.fold_ty(to),
        },
        TyKind::Raw { mutable, to } => TyKind::Raw { mutable, to: fold.fold_ty(to) },
        TyKind::Own(of) => TyKind::Own(fold.fold_ty(of)),
        TyKind::Slice(of) => TyKind::Slice(fold.fold_ty(of)),
        TyKind::Array(elem, len) => TyKind::Array(fold.fold_ty(elem), fold.fold_value(len)),
        TyKind::Simd(elem, len) => TyKind::Simd(fold.fold_ty(elem), fold.fold_value(len)),
        TyKind::Pattern { base, set } => {
            let set = fold_list(fold, set, |fold, (start, end)| {
                (fold.fold_value(start), fold.fold_value(end))
            });
            let ranges = fold.types().list(set).to_vec();
            fold.types().pattern(base, &ranges)
        }
        TyKind::Fn { marks, params, ret } => {
            fold.enter(1);
            let params = fold_list(fold, params, |fold, ty| fold.fold_ty(ty));
            let ret = fold.fold_ty(ret);
            fold.enter(-1);
            TyKind::Fn { marks, params, ret }
        }
        TyKind::Named { def, args } => TyKind::Named {
            def,
            args: fold_list(fold, args, |fold, arg| fold.fold_arg(arg)),
        },
        TyKind::Record { union, fields } => TyKind::Record {
            union,
            fields: fold_list(fold, fields, |fold, (field, ty)| (field, fold.fold_ty(ty))),
        },
        TyKind::Any { traits, origin } => TyKind::Any {
            traits: fold_traits(fold, traits),
            origin: fold.fold_origin(origin),
        },
        TyKind::Type(bounds) => TyKind::Type(fold.fold_bounds(bounds)),
        TyKind::Assoc { of, trait_args, item, args } => TyKind::Assoc {
            of: fold.fold_ty(of),
            trait_args: fold_list(fold, trait_args, |fold, arg| fold.fold_arg(arg)),
            item,
            args: fold_list(fold, args, |fold, arg| fold.fold_arg(arg)),
        },
        TyKind::Opaque { def, index, args } => TyKind::Opaque {
            def,
            index,
            args: fold_list(fold, args, |fold, arg| fold.fold_arg(arg)),
        },
        TyKind::Closure { id, args } => TyKind::Closure {
            id,
            args: fold_list(fold, args, |fold, arg| fold.fold_arg(arg)),
        },
        TyKind::Call { def, args } => TyKind::Call {
            def,
            args: fold_list(fold, args, |fold, arg| fold.fold_arg(arg)),
        },
        TyKind::FnDef { def, args } => TyKind::FnDef {
            def,
            args: fold_list(fold, args, |fold, arg| fold.fold_arg(arg)),
        },
        TyKind::Carried(args) => TyKind::Carried(fold_list(fold, args, |fold, arg| fold.fold_arg(arg))),
    })
}

struct Erase<'t> {
    types: &'t mut Types,
    /// The function types gone into so far.
    inside: u32,
}

/// Whether the origin part `part` belongs to one of the `inside` signatures
/// around it.
pub(super) fn is_inner(part: OriginPart, inside: u32) -> bool {
    match part {
        OriginPart::Fresh { depth, param, .. } | OriginPart::Place { depth, param, .. } => {
            (depth < inside) && (param != OriginPart::HEADER)
        }
        _ => false,
    }
}

impl Fold for Erase<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.types.holds[ty.0 as usize].origins {
            return ty;
        }
        // Inside a function type, what is erased depends on where the type is.
        let is_whole = self.inside == 0;
        if is_whole && let Some(&erased) = self.types.erased_tys.get(&ty) {
            return erased;
        }
        let kind = match self.types.kind(ty) {
            TyKind::Closure { id, args } => TyKind::Closure { id, args: self.types.without_carried(args) },
            TyKind::Opaque { def, index, args } => {
                TyKind::Opaque { def, index, args: self.types.without_carried(args) }
            }
            kind => kind,
        };
        let kind = fold_kind(self, kind);
        let erased = self.types.intern(kind);
        if is_whole {
            self.types.erased_tys.insert(ty, erased);
        }
        erased
    }

    fn enter(&mut self, by: i32) {
        self.inside = self.inside.wrapping_add_signed(by);
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        let inside = self.inside;
        if !self.types.list(origin).iter().any(|&part| is_inner(part, inside)) {
            return self.types.erased;
        }
        let mut parts = self.types.list(origin).to_vec();
        parts.retain(|&part| is_inner(part, inside));
        self.types.origin(parts)
    }
}

/// Takes a type out of the signature it is in: see `Types::called`.
struct Called<'t> {
    types: &'t mut Types,
    inside: u32,
    with: Origin,
}

impl Fold for Called<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn enter(&mut self, by: i32) {
        self.inside = self.inside.wrapping_add_signed(by);
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.types.holds[ty.0 as usize].origins {
            return ty;
        }
        let kind = fold_kind(self, self.types.kind(ty));
        self.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        let mut parts = self.types.list(origin).to_vec();
        for part in &mut parts {
            if let OriginPart::Fresh { depth, param, .. } | OriginPart::Place { depth, param, .. } = part
                && (*depth >= self.inside)
                && (*param != OriginPart::HEADER)
            {
                match *depth == self.inside {
                    true => return self.with,
                    false => *depth -= 1,
                }
            }
        }
        self.types.origin(parts)
    }
}

/// Adds `by` to the depth of every origin part that belongs to a signature
/// outside the type.
struct Shift<'t> {
    types: &'t mut Types,
    by: u32,
    /// The function types gone into so far.
    inside: u32,
}

impl Fold for Shift<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn enter(&mut self, by: i32) {
        self.inside = self.inside.wrapping_add_signed(by);
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if (self.by == 0) || !self.types.holds[ty.0 as usize].origins {
            return ty;
        }
        let kind = fold_kind(self, self.types.kind(ty));
        self.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        let mut parts = self.types.list(origin).to_vec();
        for part in &mut parts {
            if let OriginPart::Fresh { depth, param, .. } | OriginPart::Place { depth, param, .. } = part
                && (*depth >= self.inside)
                && (*param != OriginPart::HEADER)
            {
                *depth += self.by;
            }
        }
        self.types.origin(parts)
    }
}

struct Rename<'t> {
    types: &'t mut Types,
    f: &'t dyn Fn(u32) -> u32,
}

impl Fold for Rename<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.types.holds[ty.0 as usize].regions {
            return ty;
        }
        let kind = fold_kind(self, self.types.kind(ty));
        self.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        let mut parts = self.types.list(origin).to_vec();
        for part in &mut parts {
            if let OriginPart::Region(region) = part {
                *region = (self.f)(*region);
            }
        }
        self.types.origin(parts)
    }
}
