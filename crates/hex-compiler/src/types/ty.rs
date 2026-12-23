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

use std::hash::Hash;

use hex_syntax::{fx::HashMap, list::List, stack, symbol::Symbol};

use super::{
    intern::{Interner, Lists},
    value::Value,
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
    /// The place `path` in the parameter `param`, or in what it points at
    /// with `deref`. A whole parameter is written with the origins in its
    /// type instead, so `path` is never empty.
    Place {
        depth: u32,
        param: u32,
        deref: bool,
        path: List<Field>,
    },
}

/// What stands before `fn`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FnMarks {
    pub is_unsafe: bool,
    pub notrap: bool,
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
    /// The impl's methods must be `notrap`, as `type(notrap fn(A): R)` says.
    pub notrap: bool,
}

/// What `type(...)` holds, or what a declared bound says.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Bounds {
    pub traits: List<TraitRefId>,
    /// `?Discard` is listed, so the type may be linear (spec 5.6.10).
    pub linear: bool,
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
    Optional(TyId),
    Array(TyId, ValueId),
    Slice(TyId),
    Simd(TyId, ValueId),
    Fn {
        marks: FnMarks,
        params: List<TyId>,
        ret: TyId,
    },
    /// A declared struct or union.
    Named {
        def: DefId,
        args: List<Arg>,
    },
    /// `of::{f, g.h}`, by the path of each field.
    View {
        of: TyId,
        fields: List<List<Field>>,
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
    /// A type not known yet, while a body is inferred. No type outside the
    /// inference of one body holds any.
    Var {
        id: u32,
        class: VarClass,
    },
    /// Stands in for a type with an error, which is reported.
    Error(Reported),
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
    (Symbol, i128) => variants,
    TraitRefId => trait_refs,
    (DefId, Arg) => fixed,
    OriginPart => origin_parts,
    Field => names,
    List<Field> => paths,
}

/// What a type holds, at any depth.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Holds {
    params: bool,
    vars: bool,
    closures: bool,
    error: bool,
    /// An origin that is not erased.
    origins: bool,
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
            let mut holds = Holds {
                params: matches!(kind, TyKind::Param(_)),
                vars: matches!(kind, TyKind::Var { .. }),
                closures: matches!(kind, TyKind::Closure { .. }),
                error: matches!(kind, TyKind::Error(_)),
                origins: false,
            };
            self.each_part(kind, &mut |part| {
                let part = self.holds_of(part);
                holds.params |= part.params;
                holds.vars |= part.vars;
                holds.closures |= part.closures;
                holds.error |= part.error;
                holds.origins |= part.origins;
            });
            self.holds.push(holds);
        }
        TyId(id)
    }

    fn holds_of(&self, arg: Arg) -> Holds {
        match arg {
            Arg::Ty(ty) => self.holds[ty.0 as usize],
            Arg::Value(value) => Holds {
                params: self.value(value).as_constant().is_none(),
                vars: self.value(value).has_var(),
                ..Holds::default()
            },
            Arg::Origin(origin) => Holds {
                params: self
                    .list(origin)
                    .iter()
                    .any(|part| matches!(part, OriginPart::Generic(_))),
                origins: origin != self.erased,
                ..Holds::default()
            },
        }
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
        self.each_part(self.kind(ty), &mut |part| {
            if let Arg::Ty(part) = part {
                found = found.or_else(|| self.error_in(part));
            }
        });
        found
    }

    pub fn has_error(&self, arg: Arg) -> bool {
        self.holds_of(arg).error
    }

    /// Whether a parameter known at compile time is in `arg`.
    pub fn has_params(&self, arg: Arg) -> bool {
        self.holds_of(arg).params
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

    /// The origin holding `parts`, in its one form.
    pub fn origin(&mut self, mut parts: Vec<OriginPart>) -> Origin {
        if parts.contains(&OriginPart::Erased) {
            return self.erased;
        }
        parts.sort_by_key(|&part| self.origin_key(part));
        parts.dedup();
        if parts.len() > 1 {
            parts.retain(|part| *part != OriginPart::Static);
        }
        self.list_of(&parts)
    }

    /// The order of the parts of an origin.
    fn origin_key(&self, part: OriginPart) -> (u8, u32, u32, u32, bool, Vec<Field>) {
        match part {
            OriginPart::Erased => (0, 0, 0, 0, false, Vec::new()),
            OriginPart::Static => (1, 0, 0, 0, false, Vec::new()),
            OriginPart::Generic(id) => (2, id.owner.index() as u32, id.index, 0, false, Vec::new()),
            OriginPart::Fresh { depth, param, index } => (3, depth, param, index, false, Vec::new()),
            OriginPart::Place { depth, param, deref, path } => (4, depth, param, 0, deref, self.list(path).to_vec()),
        }
    }

    /// The type with every origin in it erased.
    pub fn erase(&mut self, ty: TyId) -> TyId {
        Erase { types: self }.fold_ty(ty)
    }

    pub fn erase_arg(&mut self, arg: Arg) -> Arg {
        Erase { types: self }.fold_arg(arg)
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
            TyKind::Raw { mutable: _, to: part }
            | TyKind::Optional(part)
            | TyKind::Slice(part)
            | TyKind::View { of: part, fields: _ } => f(Arg::Ty(part)),
            TyKind::Array(elem, len) | TyKind::Simd(elem, len) => {
                f(Arg::Ty(elem));
                f(Arg::Value(len));
            }
            TyKind::Fn { marks: _, params, ret } => {
                self.list(params).iter().for_each(|&ty| f(Arg::Ty(ty)));
                f(Arg::Ty(ret));
            }
            TyKind::Named { def: _, args }
            | TyKind::Opaque { args, .. }
            | TyKind::Call { def: _, args }
            | TyKind::Closure { id: _, args } => {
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
        value
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin;

    /// Called with 1 before the parts of a function type, and with -1 after
    /// them.
    fn enter(&mut self, _by: i32) {}

    fn fold_arg(&mut self, arg: Arg) -> Arg {
        match arg {
            Arg::Ty(ty) => Arg::Ty(self.fold_ty(ty)),
            Arg::Value(value) => Arg::Value(self.fold_value(value)),
            Arg::Origin(origin) => Arg::Origin(self.fold_origin(origin)),
        }
    }

    fn fold_trait_ref(&mut self, trait_ref: TraitRef) -> TraitRef {
        TraitRef {
            args: fold_list(self, trait_ref.args, Self::fold_arg),
            fixed: fold_list(self, trait_ref.fixed, |fold, (item, arg)| (item, fold.fold_arg(arg))),
            ..trait_ref
        }
    }

    fn fold_bounds(&mut self, bounds: Bounds) -> Bounds {
        Bounds {
            traits: fold_traits(self, bounds.traits),
            linear: bounds.linear,
            outlives: match bounds.outlives.is_empty() {
                true => bounds.outlives,
                false => self.fold_origin(bounds.outlives),
            },
        }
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
        TyKind::Optional(of) => TyKind::Optional(fold.fold_ty(of)),
        TyKind::Slice(of) => TyKind::Slice(fold.fold_ty(of)),
        TyKind::Array(elem, len) => TyKind::Array(fold.fold_ty(elem), fold.fold_value(len)),
        TyKind::Simd(elem, len) => TyKind::Simd(fold.fold_ty(elem), fold.fold_value(len)),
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
        TyKind::View { of, fields } => TyKind::View { of: fold.fold_ty(of), fields },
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
    })
}

struct Erase<'t> {
    types: &'t mut Types,
}

impl Fold for Erase<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.types.holds[ty.0 as usize].origins {
            return ty;
        }
        if let Some(&erased) = self.types.erased_tys.get(&ty) {
            return erased;
        }
        let kind = fold_kind(self, self.types.kind(ty));
        let erased = self.types.intern(kind);
        self.types.erased_tys.insert(ty, erased);
        erased
    }

    fn fold_origin(&mut self, _: Origin) -> Origin {
        self.types.erased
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
