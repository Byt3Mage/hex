//! The type representation. Every type is a `TyKind` stored once in `Types`
//! and named by a `TyId`; two types are equal exactly when their ids are
//! equal, so comparing types never walks a tree.
//!
//! A `TyKind` is `Copy`: the lists it holds (parameters, arguments, fields,
//! variants, traits) are `List`s into arenas in `Types`, values such as
//! array lengths are `PolyId`s, and trait references are `TraitRefId`s,
//! each stored once. Reading a type never allocates, and equal parts have
//! equal ids, so the derived equality on `TyKind` is equality of types.
//!
//! Types from the core library, such as `List(T)` and `Ordering`, are
//! ordinary `Named` types. The only built-in types are the primitives in
//! `Prim`.
//!
//! # How to add a primitive type
//!
//! Add the variant to `Prim` and its spelling to `PRIM_NAMES`, and add the
//! same spelling as a row in the `builtins!` table in `resolve/mod.rs` so
//! the name resolves. `lower_ty` maps the resolved builtin to the `Prim`.

use std::{hash::Hash, marker::PhantomData};

pub use crate::list::List;

use super::{
    intern::{Interner, Lists},
    poly::Poly,
};
use crate::{resolve::DefId, syntax::symbol::Symbol};

/// An interned type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TyId(u32);

impl TyId {
    /// The type of an expression that already has a reported error. Using
    /// it instead of a guess means one mistake produces one diagnostic.
    pub const ERROR: TyId = TyId(0);

    /// The type's number, as a `type` value holds it at compile time.
    pub fn index(self) -> u32 {
        self.0
    }

    /// The type a `type` value holds. The number must come from `index`.
    pub fn from_index(index: u32) -> TyId {
        TyId(index)
    }
}

crate::idx!(TyId);
crate::dense_key!(TyId);

/// The primitive types. `int`, `uint` and `float` are spellings of `I64`,
/// `U64` and `F64`, not separate types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Prim {
    Bool,
    Char,
    Void,
    Never,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
    /// The unsized string slice, only ever behind a reference as `&str`.
    Str,
}

/// How each primitive is written, for diagnostics.
pub const PRIM_NAMES: &[(Prim, &str)] = &[
    (Prim::Bool, "bool"),
    (Prim::Char, "char"),
    (Prim::Void, "void"),
    (Prim::Never, "never"),
    (Prim::I8, "i8"),
    (Prim::I16, "i16"),
    (Prim::I32, "i32"),
    (Prim::I64, "i64"),
    (Prim::U8, "u8"),
    (Prim::U16, "u16"),
    (Prim::U32, "u32"),
    (Prim::U64, "u64"),
    (Prim::F32, "f32"),
    (Prim::F64, "f64"),
    (Prim::Str, "str"),
];

impl Prim {
    pub fn name(self) -> &'static str {
        PRIM_NAMES
            .iter()
            .find(|(prim, _)| *prim == self)
            .map(|(_, name)| *name)
            .expect("every primitive has a row in PRIM_NAMES")
    }

    pub fn is_int(self) -> bool {
        matches!(
            self,
            Prim::I8 | Prim::I16 | Prim::I32 | Prim::I64 | Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64
        )
    }

    pub fn is_float(self) -> bool {
        matches!(self, Prim::F32 | Prim::F64)
    }
}

/// The `index`th generic parameter of the definition `owner`: a parameter
/// in `<...>` of a function or impl, or in `(...)` of a struct, union or
/// trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GenericId {
    pub owner: DefId,
    pub index: u32,
}

impl GenericId {
    /// The index of `Self` inside a trait. `Self` there is a type parameter
    /// like any other, bounded by the trait itself; giving it an index no
    /// declared parameter can reach keeps it apart from them.
    pub const SELF: u32 = u32::MAX;
}

/// An inference variable, alive only while one body is being checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VarId(pub u32);

/// What an inference variable may become. The kind is part of the variable's
/// type, so trait solving can tell an integer literal from an unknown type
/// without asking the inference tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VarKind {
    /// Any type.
    Any,
    /// An integer type, from an integer literal.
    Int,
    /// A float type, from a float literal.
    Float,
}

/// A closure expression, named by the definition whose body holds it and
/// its position in that body's tree: inside an unrolled `comptime for`,
/// each iteration's copy is a closure of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ClosureId {
    pub owner: DefId,
    /// The closure's position in `Thir::closures` of the body that
    /// holds it, as that body is checked for the instance.
    pub index: u32,
}

/// A field of an anonymous struct or union: named, or positional as in a
/// tuple `struct { int, bool }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Field {
    Named(Symbol),
    Index(u32),
}

/// One argument of a named type: a type, as in `List(int)`, or a value, as
/// in the `8` of `Grid(f32, 8)`. Values of `bool`, `char` and plain enums
/// are stored as integers; the parameter's declared type says which.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Arg {
    Ty(TyId),
    Value(PolyId),
}

/// An interned value: a `Poly` stored once in `Types`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PolyId(u32);

/// An interned trait reference, stored once in `Types`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TraitRefId(u32);

/// A list being built on the scratch stack of `T`s (see `Types::begin`).
pub struct Mark<T> {
    at: usize,
    _of: PhantomData<fn() -> T>,
}

/// A trait applied to its arguments, as written in a bound, an impl or an
/// `any(...)`: `Ord`, `FromResidual(?never)`, or `Call(struct { int })`.
/// `assoc` fixes associated types, which only the function-type sugar does:
/// `type(fn(int): bool)` is `Call(struct { int })` with `Output = bool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TraitRef {
    pub def: DefId,
    pub args: List<Arg>,
    pub assoc: List<(DefId, TyId)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TyKind {
    Prim(Prim),
    /// `&T` or `&mut T`.
    Ref {
        mutable: bool,
        to: TyId,
    },
    /// `*raw T`, usable only inside `unsafe`.
    Raw(TyId),
    /// `?T`.
    Optional(TyId),
    /// `[T; N]`.
    Array(TyId, PolyId),
    /// `[T]`, only ever behind a reference.
    Slice(TyId),
    /// `fn(A, B): R`.
    Fn {
        params: List<TyId>,
        ret: TyId,
    },
    /// A declared struct, union or enum applied to its arguments, such as
    /// `List(int)` or `Ordering`.
    Named {
        def: DefId,
        args: List<Arg>,
    },
    /// An anonymous `struct { ... }` or `union { ... }`, including tuples.
    Record {
        union: bool,
        fields: List<(Field, TyId)>,
    },
    /// An anonymous `enum(B) { ... }`: its backing type and each variant's
    /// value.
    Enum {
        backing: TyId,
        variants: List<(Symbol, i64)>,
    },
    /// `any(A, B)`: a value of unknown type with these traits, only ever
    /// behind a reference.
    Any(List<TraitRefId>),
    /// A generic parameter, inside the definition that declares it.
    Param(GenericId),
    /// An associated type of a generic parameter, such as `T::Output` where
    /// `T: type(Add(int))`: `item` is the trait's `const Output: type`, and
    /// `args` are the trait's arguments, which choose between impls such
    /// as `Mul(f32)` and `Mul(Vec2)` once `of` is known.
    Assoc {
        of: TyId,
        args: List<Arg>,
        item: DefId,
    },
    /// An inference variable and what it may become.
    Var(VarId, VarKind),
    /// The type of one closure: every closure has a type of its own. The
    /// signature and the types of the captured locals are part of it, so
    /// trait solving can see that it implements `Call` and whether it is
    /// `Copy` without asking the body that holds it. `args` are the generic
    /// arguments of the function that holds it (see `items::identity_args`
    /// for their order), so each instance of a generic function gives its
    /// closures types of their own.
    Closure {
        id: ClosureId,
        args: List<Arg>,
        params: List<TyId>,
        ret: TyId,
        captures: List<TyId>,
    },
    /// `type` or `type(A, B)`: the type of types, with trait bounds.
    Type(List<TraitRefId>),
    /// A type function applied to arguments that depend on generic
    /// parameters, such as `Pair(T)`: it cannot run until they are known,
    /// so it is kept as written and compared by its parts, like an opaque
    /// term in a value. Substituting concrete arguments runs it.
    Call {
        def: DefId,
        args: List<Arg>,
    },
    /// A type that could not be determined; see `TyId::ERROR`.
    Error,
}

/// A rewrite of the parts of a type: substitution, resolving inference
/// variables, and normalizing all go through `fold_kind`, so the list of
/// which variants hold which parts is written once. A fold that only reads
/// uses `Types::each_part` instead.
pub trait Fold {
    /// Where new lists and values are interned.
    fn types(&mut self) -> &mut Types;

    /// The replacement for one type inside the type being rebuilt.
    fn fold_ty(&mut self, ty: TyId) -> TyId;

    /// The replacement for one value inside the type, such as an array
    /// length. Values are kept unless the fold says otherwise.
    fn fold_value(&mut self, value: PolyId) -> PolyId {
        value
    }
}

/// `kind` with every directly contained type and value passed through
/// `fold`. The fold decides whether to recurse further.
pub fn fold_kind(kind: TyKind, fold: &mut impl Fold) -> TyKind {
    match kind {
        TyKind::Prim(_) | TyKind::Param(_) | TyKind::Var(..) | TyKind::Error => kind,
        TyKind::Ref { mutable, to } => TyKind::Ref { mutable, to: fold.fold_ty(to) },
        TyKind::Raw(to) => TyKind::Raw(fold.fold_ty(to)),
        TyKind::Optional(to) => TyKind::Optional(fold.fold_ty(to)),
        TyKind::Array(elem, len) => TyKind::Array(fold.fold_ty(elem), fold.fold_value(len)),
        TyKind::Slice(elem) => TyKind::Slice(fold.fold_ty(elem)),
        TyKind::Fn { params, ret } => TyKind::Fn {
            params: fold_tys(params, fold),
            ret: fold.fold_ty(ret),
        },
        TyKind::Named { def, args } => TyKind::Named { def, args: fold_args(args, fold) },
        TyKind::Record { union, fields } => {
            let mark = fold.types().begin();
            for i in 0..fields.len() {
                let (field, ty) = fold.types().at(fields, i);
                let ty = fold.fold_ty(ty);
                fold.types().push((field, ty));
            }
            TyKind::Record { union, fields: fold.types().finish(mark) }
        }
        TyKind::Enum { backing, variants } => TyKind::Enum { backing: fold.fold_ty(backing), variants },
        // A substitution can make two of the traits equal; the order (by
        // trait path) is unchanged, so equal ones are neighbours.
        TyKind::Any(traits) => TyKind::Any(fold_traits(traits, fold)),
        TyKind::Assoc { of, args, item } => TyKind::Assoc {
            of: fold.fold_ty(of),
            args: fold_args(args, fold),
            item,
        },
        TyKind::Type(bounds) => TyKind::Type(fold_traits(bounds, fold)),
        TyKind::Call { def, args } => TyKind::Call { def, args: fold_args(args, fold) },
        TyKind::Closure { id, args, params, ret, captures } => TyKind::Closure {
            id,
            args: fold_args(args, fold),
            params: fold_tys(params, fold),
            ret: fold.fold_ty(ret),
            captures: fold_tys(captures, fold),
        },
    }
}

/// `trait_ref` with its arguments and fixed associated types passed
/// through `fold`.
pub fn fold_trait_ref(trait_ref: TraitRef, fold: &mut impl Fold) -> TraitRef {
    let args = fold_args(trait_ref.args, fold);
    let mark = fold.types().begin();
    for i in 0..trait_ref.assoc.len() {
        let (item, ty) = fold.types().at(trait_ref.assoc, i);
        let ty = fold.fold_ty(ty);
        fold.types().push((item, ty));
    }
    TraitRef {
        def: trait_ref.def,
        args,
        assoc: fold.types().finish(mark),
    }
}

/// Every type in `tys` passed through `fold`.
pub fn fold_tys(tys: List<TyId>, fold: &mut impl Fold) -> List<TyId> {
    let mark = fold.types().begin();
    for i in 0..tys.len() {
        let ty = fold.types().at(tys, i);
        let ty = fold.fold_ty(ty);
        fold.types().push(ty);
    }
    fold.types().finish(mark)
}

/// Every argument in `args` passed through `fold`.
pub fn fold_args(args: List<Arg>, fold: &mut impl Fold) -> List<Arg> {
    let mark = fold.types().begin();
    for i in 0..args.len() {
        let arg = match fold.types().at(args, i) {
            Arg::Ty(ty) => Arg::Ty(fold.fold_ty(ty)),
            Arg::Value(value) => Arg::Value(fold.fold_value(value)),
        };
        fold.types().push(arg);
    }
    fold.types().finish(mark)
}

/// Every trait in `traits` passed through `fold`, with neighbours that
/// became equal merged.
fn fold_traits(traits: List<TraitRefId>, fold: &mut impl Fold) -> List<TraitRefId> {
    let mark = fold.types().begin();
    let mut last = None;
    for i in 0..traits.len() {
        let id = fold.types().at(traits, i);
        let trait_ref = fold.types().trait_ref(id);
        let trait_ref = fold_trait_ref(trait_ref, fold);
        let id = fold.types().intern_trait_ref(trait_ref);
        if last != Some(id) {
            fold.types().push(id);
            last = Some(id);
        }
    }
    fold.types().finish(mark)
}

/// A kind of element `Types` keeps lists of.
pub trait Listed: Copy + Hash + Eq {
    fn lists(types: &Types) -> &Lists<Self>;
    fn lists_mut(types: &mut Types) -> &mut Lists<Self>;
}

macro_rules! listed {
    ($($ty:ty => $field:ident),* $(,)?) => {$(
        impl Listed for $ty {
            #[inline]
            fn lists(types: &Types) -> &Lists<Self> {
                &types.$field
            }

            #[inline]
            fn lists_mut(types: &mut Types) -> &mut Lists<Self> {
                &mut types.$field
            }
        }
    )*};
}

listed! {
    TyId => tys,
    Arg => args,
    (Field, TyId) => fields,
    (Symbol, i64) => variants,
    TraitRefId => traits,
    (DefId, TyId) => assoc,
}

/// Every type of one compilation, each stored once, with the lists, trait
/// references and values they hold.
#[derive(Default)]
pub struct Types {
    kinds: Interner<TyKind>,
    trait_refs: Interner<TraitRef>,
    polys: Interner<Poly>,
    tys: Lists<TyId>,
    args: Lists<Arg>,
    fields: Lists<(Field, TyId)>,
    variants: Lists<(Symbol, i64)>,
    traits: Lists<TraitRefId>,
    assoc: Lists<(DefId, TyId)>,
}

impl Types {
    /// An interner holding only `Error`, at `TyId::ERROR`.
    pub fn new() -> Types {
        let mut types = Types::default();
        let error = types.intern(TyKind::Error);
        assert_eq!(error, TyId::ERROR);
        types
    }

    /// The id of `kind`, adding it on first use.
    #[inline]
    pub fn intern(&mut self, kind: TyKind) -> TyId {
        TyId(self.kinds.intern(kind))
    }

    #[inline]
    pub fn kind(&self, id: TyId) -> TyKind {
        *self.kinds.get(id.0)
    }

    pub fn prim(&mut self, prim: Prim) -> TyId {
        self.intern(TyKind::Prim(prim))
    }

    /// The elements of `list`.
    #[inline]
    pub fn list<T: Listed>(&self, list: List<T>) -> &[T] {
        let (start, len) = list.parts();
        T::lists(self).get(start, len)
    }

    /// The `index`th element of `list`.
    #[inline]
    pub fn at<T: Listed>(&self, list: List<T>, index: usize) -> T {
        self.list(list)[index]
    }

    /// The list of `values`, adding it on first use.
    pub fn intern_list<T: Listed>(&mut self, values: &[T]) -> List<T> {
        List::from_parts(T::lists_mut(self).intern(values))
    }

    /// Starts a list on the scratch stack of `T`s; `push` adds to it and
    /// `finish` interns it. Lists may be built inside one another, as long
    /// as each finishes before the one around it pushes again.
    #[inline]
    pub fn begin<T: Listed>(&self) -> Mark<T> {
        Mark { at: T::lists(self).begin(), _of: PhantomData }
    }

    #[inline]
    pub fn push<T: Listed>(&mut self, value: T) {
        T::lists_mut(self).push(value);
    }

    pub fn finish<T: Listed>(&mut self, mark: Mark<T>) -> List<T> {
        List::from_parts(T::lists_mut(self).finish(mark.at))
    }

    /// The elements `range` of `list`, as a list of their own.
    pub fn sub_list<T: Listed>(&mut self, list: List<T>, range: std::ops::Range<usize>) -> List<T> {
        let mark = self.begin();
        for i in range {
            let value = self.at(list, i);
            self.push(value);
        }
        self.finish(mark)
    }

    /// The elements of `first`, then `middle` if given, then those of
    /// `last`, as one list.
    pub fn join<T: Listed>(&mut self, first: List<T>, middle: Option<T>, last: List<T>) -> List<T> {
        let mark = self.begin();
        for i in 0..first.len() {
            let value = self.at(first, i);
            self.push(value);
        }
        if let Some(value) = middle {
            self.push(value);
        }
        for i in 0..last.len() {
            let value = self.at(last, i);
            self.push(value);
        }
        self.finish(mark)
    }

    /// The list of what `values` yields. `values` must not need `Types`;
    /// use `begin` and `push` when computing an element does.
    pub fn collect<T: Listed>(&mut self, values: impl IntoIterator<Item = T>) -> List<T> {
        let mark = self.begin();
        for value in values {
            self.push(value);
        }
        self.finish(mark)
    }

    #[inline]
    pub fn poly(&self, id: PolyId) -> &Poly {
        self.polys.get(id.0)
    }

    pub fn intern_poly(&mut self, poly: Poly) -> PolyId {
        PolyId(self.polys.intern(poly))
    }

    /// The constant `value`, as an interned value.
    pub fn constant(&mut self, value: i64) -> PolyId {
        self.intern_poly(Poly::constant(value))
    }

    #[inline]
    pub fn trait_ref(&self, id: TraitRefId) -> TraitRef {
        *self.trait_refs.get(id.0)
    }

    pub fn intern_trait_ref(&mut self, trait_ref: TraitRef) -> TraitRefId {
        TraitRefId(self.trait_refs.intern(trait_ref))
    }

    /// The trait references of `traits`, as values.
    pub fn trait_refs(&self, traits: List<TraitRefId>) -> impl Iterator<Item = TraitRef> + '_ {
        self.list(traits).iter().map(|&id| self.trait_ref(id))
    }

    /// Calls `part` on each type and value directly inside `kind`, such as
    /// a field's type or an array length, as an `Arg`. The read-only twin
    /// of `fold_kind`.
    pub fn each_part(&self, kind: TyKind, part: &mut impl FnMut(Arg)) {
        let tys =
            |list: List<TyId>, part: &mut dyn FnMut(Arg)| self.list(list).iter().for_each(|&ty| part(Arg::Ty(ty)));
        let args = |list: List<Arg>, part: &mut dyn FnMut(Arg)| self.list(list).iter().for_each(|&arg| part(arg));
        match kind {
            TyKind::Prim(_) | TyKind::Param(_) | TyKind::Var(..) | TyKind::Error => {}
            TyKind::Ref { to, .. } | TyKind::Raw(to) | TyKind::Optional(to) | TyKind::Slice(to) => part(Arg::Ty(to)),
            TyKind::Array(elem, len) => {
                part(Arg::Ty(elem));
                part(Arg::Value(len));
            }
            TyKind::Fn { params, ret } => {
                tys(params, part);
                part(Arg::Ty(ret));
            }
            TyKind::Named { args: list, .. } | TyKind::Call { args: list, .. } => args(list, part),
            TyKind::Record { fields, .. } => self.list(fields).iter().for_each(|&(_, ty)| part(Arg::Ty(ty))),
            TyKind::Enum { backing, .. } => part(Arg::Ty(backing)),
            TyKind::Any(traits) | TyKind::Type(traits) => {
                for trait_ref in self.trait_refs(traits) {
                    args(trait_ref.args, part);
                    self.list(trait_ref.assoc).iter().for_each(|&(_, ty)| part(Arg::Ty(ty)));
                }
            }
            TyKind::Assoc { of, args: list, .. } => {
                part(Arg::Ty(of));
                args(list, part);
            }
            TyKind::Closure { args: list, params, ret, captures, .. } => {
                args(list, part);
                tys(params, part);
                part(Arg::Ty(ret));
                tys(captures, part);
            }
        }
    }

    /// Whether `ty` mentions a generic parameter or an inference variable
    /// anywhere, in a value such as an array length too: whether it still
    /// depends on something not known yet.
    pub fn mentions_params(&self, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) => true,
            kind => {
                let mut found = false;
                self.each_part(kind, &mut |part| {
                    found = found
                        || match part {
                            Arg::Ty(part) => self.mentions_params(part),
                            Arg::Value(value) => self.poly(value).mentions(&|_| true),
                        }
                });
                found
            }
        }
    }

    /// Whether `ty` is or contains the error type. Checks that compare two
    /// types skip any that do, because the error was already reported.
    pub fn contains_error(&self, ty: TyId) -> bool {
        self.contains(ty, TyId::ERROR)
    }

    /// Whether an inference variable appears anywhere in `ty`, including
    /// `ty` itself.
    pub fn contains_var(&self, ty: TyId) -> bool {
        if matches!(self.kind(ty), TyKind::Var(..)) {
            return true;
        }
        let mut found = false;
        self.each_part(self.kind(ty), &mut |part| {
            found = found || matches!(part, Arg::Ty(part) if self.contains_var(part))
        });
        found
    }

    /// Whether `target` appears anywhere in `ty`, including `ty` itself.
    pub fn contains(&self, ty: TyId, target: TyId) -> bool {
        if ty == target {
            return true;
        }
        let mut found = false;
        self.each_part(self.kind(ty), &mut |part| {
            found = found || matches!(part, Arg::Ty(part) if self.contains(part, target))
        });
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_kinds_share_an_id() {
        let mut types = Types::new();
        let int = types.prim(Prim::I64);
        let a = types.intern(TyKind::Ref { mutable: false, to: int });
        let b = types.intern(TyKind::Ref { mutable: false, to: int });
        let c = types.intern(TyKind::Ref { mutable: true, to: int });
        assert_eq!(a, b);
        assert_ne!(a, c);
        assert_eq!(types.kind(a), TyKind::Ref { mutable: false, to: int });
    }

    #[test]
    fn error_is_the_first_type() {
        let types = Types::new();
        assert_eq!(types.kind(TyId::ERROR), TyKind::Error);
    }

    #[test]
    fn every_primitive_has_a_name() {
        for &(prim, name) in PRIM_NAMES {
            assert_eq!(prim.name(), name);
        }
        assert!(Prim::U8.is_int() && !Prim::U8.is_float());
        assert!(Prim::F32.is_float() && !Prim::Bool.is_int());
    }

    #[test]
    fn equal_lists_make_equal_types() {
        let mut types = Types::new();
        let int = types.prim(Prim::I64);
        let bool = types.prim(Prim::Bool);
        let params = types.intern_list(&[int, bool]);
        let again = types.collect([int, bool]);
        let a = types.intern(TyKind::Fn { params, ret: int });
        let b = types.intern(TyKind::Fn { params: again, ret: int });
        assert_eq!(a, b);
        assert_eq!(types.list(params), &[int, bool]);
        assert!(types.contains(a, bool) && !types.contains(bool, int));
    }
}
