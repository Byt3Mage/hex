//! The type representation. Every type is a `TyKind` stored once in `Types`
//! and named by a `TyId`; two types are equal exactly when their ids are
//! equal, so comparing types never walks a tree.
//!
//! Types from the core library, such as `Vec(T)` and `Ordering`, are
//! ordinary `Named` types. The only built-in types are the primitives in
//! `Prim`.
//!
//! # How to add a primitive type
//!
//! Add the variant to `Prim` and its spelling to `PRIM_NAMES`, and add the
//! same spelling as a row in the `builtins!` table in `resolve/mod.rs` so
//! the name resolves. `lower_ty` maps the resolved builtin to the `Prim`.

use std::collections::HashMap;

use super::{poly::Poly, thir::FrameId};
use crate::{
    resolve::DefId,
    syntax::{ast::ExprId, symbol::Symbol},
};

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
/// the frame of that body it was checked in: inside an unrolled
/// `comptime for`, each iteration's copy is a closure of its own (see
/// `thir`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ClosureId {
    pub owner: DefId,
    pub expr: ExprId,
    pub frame: FrameId,
}

/// A field of an anonymous struct or union: named, or positional as in a
/// tuple `struct { int, bool }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Field {
    Named(Symbol),
    Index(u32),
}

/// One argument of a named type: a type, as in `Vec(int)`, or a value, as
/// in the `8` of `Grid(f32, 8)`. Values of `bool`, `char` and plain enums
/// are stored as integers; the parameter's declared type says which.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Arg {
    Ty(TyId),
    Value(Poly),
}

/// A trait applied to its arguments, as written in a bound, an impl or an
/// `any(...)`: `Ord`, `FromResidual(?never)`, or `Call(struct { int })`.
/// `assoc` fixes associated types, which only the function-type sugar does:
/// `type(fn(int): bool)` is `Call(struct { int })` with `Output = bool`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TraitRef {
    pub def: DefId,
    pub args: Box<[Arg]>,
    pub assoc: Box<[(DefId, TyId)]>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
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
    Array(TyId, Poly),
    /// `[T]`, only ever behind a reference.
    Slice(TyId),
    /// `fn(A, B): R`.
    Fn {
        params: Box<[TyId]>,
        ret: TyId,
    },
    /// A declared struct, union or enum applied to its arguments, such as
    /// `Vec(int)` or `Ordering`.
    Named {
        def: DefId,
        args: Box<[Arg]>,
    },
    /// An anonymous `struct { ... }` or `union { ... }`, including tuples.
    Record {
        union: bool,
        fields: Box<[(Field, TyId)]>,
    },
    /// An anonymous `enum(B) { ... }`: its backing type and each variant's
    /// value.
    Enum {
        backing: TyId,
        variants: Box<[(Symbol, i64)]>,
    },
    /// `any(A, B)`: a value of unknown type with these traits, only ever
    /// behind a reference.
    Any(Box<[TraitRef]>),
    /// A generic parameter, inside the definition that declares it.
    Param(GenericId),
    /// An associated type of a generic parameter, such as `T::Output` where
    /// `T: type(Add(int))`: `item` is the trait's `const Output: type`, and
    /// `args` are the trait's arguments, which choose between impls such
    /// as `Mul(f32)` and `Mul(Vec2)` once `of` is known.
    Assoc {
        of: TyId,
        args: Box<[Arg]>,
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
        args: Box<[Arg]>,
        params: Box<[TyId]>,
        ret: TyId,
        captures: Box<[TyId]>,
    },
    /// `type` or `type(A, B)`: the type of types, with trait bounds.
    Type(Box<[TraitRef]>),
    /// A type function applied to arguments that depend on generic
    /// parameters, such as `Pair(T)`: it cannot run until they are known,
    /// so it is kept as written and compared by its parts, like an opaque
    /// term in a value. Substituting concrete arguments runs it.
    Call {
        def: DefId,
        args: Box<[Arg]>,
    },
    /// A type that could not be determined; see `TyId::ERROR`.
    Error,
}

/// A rewrite of the parts of a type: substitution, resolving inference
/// variables, and searching a type all go through `TyKind::fold`, so the
/// list of which variants hold which parts is written once.
pub trait Fold {
    /// The replacement for one type inside the type being rebuilt.
    fn fold_ty(&mut self, ty: TyId) -> TyId;

    /// The replacement for one value inside the type, such as an array
    /// length. Values are kept unless the fold says otherwise.
    fn fold_value(&mut self, value: &Poly) -> Poly {
        value.clone()
    }
}

impl TyKind {
    /// This type with every directly contained type and value passed
    /// through `fold`. The fold decides whether to recurse further.
    pub fn fold(&self, fold: &mut impl Fold) -> TyKind {
        match self {
            TyKind::Prim(_) | TyKind::Param(_) | TyKind::Var(..) | TyKind::Error => self.clone(),
            TyKind::Ref { mutable, to } => TyKind::Ref { mutable: *mutable, to: fold.fold_ty(*to) },
            TyKind::Raw(to) => TyKind::Raw(fold.fold_ty(*to)),
            TyKind::Optional(to) => TyKind::Optional(fold.fold_ty(*to)),
            TyKind::Array(elem, len) => TyKind::Array(fold.fold_ty(*elem), fold.fold_value(len)),
            TyKind::Slice(elem) => TyKind::Slice(fold.fold_ty(*elem)),
            TyKind::Fn { params, ret } => TyKind::Fn {
                params: params.iter().map(|&p| fold.fold_ty(p)).collect(),
                ret: fold.fold_ty(*ret),
            },
            TyKind::Named { def, args } => TyKind::Named { def: *def, args: fold_args(args, fold) },
            TyKind::Record { union, fields } => TyKind::Record {
                union: *union,
                fields: fields.iter().map(|&(field, ty)| (field, fold.fold_ty(ty))).collect(),
            },
            TyKind::Enum { backing, variants } => TyKind::Enum {
                backing: fold.fold_ty(*backing),
                variants: variants.clone(),
            },
            TyKind::Any(traits) => TyKind::Any(traits.iter().map(|t| t.fold(fold)).collect()),
            TyKind::Assoc { of, args, item } => TyKind::Assoc {
                of: fold.fold_ty(*of),
                args: fold_args(args, fold),
                item: *item,
            },
            TyKind::Type(bounds) => TyKind::Type(bounds.iter().map(|t| t.fold(fold)).collect()),
            TyKind::Call { def, args } => TyKind::Call { def: *def, args: fold_args(args, fold) },
            TyKind::Closure { id, args, params, ret, captures } => TyKind::Closure {
                id: *id,
                args: fold_args(args, fold),
                params: params.iter().map(|&p| fold.fold_ty(p)).collect(),
                ret: fold.fold_ty(*ret),
                captures: captures.iter().map(|&c| fold.fold_ty(c)).collect(),
            },
        }
    }
}

impl TraitRef {
    /// This trait reference with its arguments and fixed associated types
    /// passed through `fold`.
    pub fn fold(&self, fold: &mut impl Fold) -> TraitRef {
        TraitRef {
            def: self.def,
            args: fold_args(&self.args, fold),
            assoc: self.assoc.iter().map(|&(item, ty)| (item, fold.fold_ty(ty))).collect(),
        }
    }
}

fn fold_args(args: &[Arg], fold: &mut impl Fold) -> Box<[Arg]> {
    args.iter()
        .map(|arg| match arg {
            Arg::Ty(ty) => Arg::Ty(fold.fold_ty(*ty)),
            Arg::Value(value) => Arg::Value(fold.fold_value(value)),
        })
        .collect()
}

/// Every type of one compilation, each stored once.
pub struct Types {
    kinds: Vec<TyKind>,
    ids: HashMap<TyKind, TyId>,
}

impl Default for Types {
    fn default() -> Self {
        Self::new()
    }
}

impl Types {
    /// An interner holding only `Error`, at `TyId::ERROR`.
    pub fn new() -> Types {
        let mut types = Types { kinds: Vec::new(), ids: HashMap::new() };
        let error = types.intern(TyKind::Error);
        assert_eq!(error, TyId::ERROR);
        types
    }

    /// The id of `kind`, adding it on first use.
    pub fn intern(&mut self, kind: TyKind) -> TyId {
        if let Some(&id) = self.ids.get(&kind) {
            return id;
        }
        let id = TyId(self.kinds.len() as u32);
        self.kinds.push(kind.clone());
        self.ids.insert(kind, id);
        id
    }

    /// Whether `ty` mentions a generic parameter or an inference variable
    /// anywhere, in a value such as an array length too: whether it still
    /// depends on something not known yet.
    pub fn mentions_params(&self, ty: TyId) -> bool {
        struct Search<'a> {
            types: &'a Types,
            found: bool,
        }
        impl Fold for Search<'_> {
            fn fold_ty(&mut self, ty: TyId) -> TyId {
                match self.types.kind(ty) {
                    TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) => {
                        self.found = true
                    }
                    kind => {
                        kind.clone().fold(self);
                    }
                }
                ty
            }

            fn fold_value(&mut self, value: &Poly) -> Poly {
                self.found |= value.mentions(&|_| true);
                value.clone()
            }
        }
        let mut search = Search { types: self, found: false };
        search.fold_ty(ty);
        search.found
    }

    pub fn kind(&self, id: TyId) -> &TyKind {
        &self.kinds[id.0 as usize]
    }

    pub fn prim(&mut self, prim: Prim) -> TyId {
        self.intern(TyKind::Prim(prim))
    }

    /// Whether `ty` is or contains the error type. Checks that compare two
    /// types skip any that do, because the error was already reported.
    pub fn contains_error(&self, ty: TyId) -> bool {
        self.contains(ty, TyId::ERROR)
    }

    /// Whether `target` appears anywhere in `ty`, including `ty` itself.
    pub fn contains(&self, ty: TyId, target: TyId) -> bool {
        /// Walks the type and records whether it met `target`. Folding
        /// rebuilds each part, which this ignores; only `found` matters.
        struct Search<'a> {
            types: &'a Types,
            target: TyId,
            found: bool,
        }
        impl Fold for Search<'_> {
            fn fold_ty(&mut self, ty: TyId) -> TyId {
                if ty == self.target {
                    self.found = true;
                } else if !self.found {
                    self.types.kind(ty).fold(self);
                }
                ty
            }
        }
        let mut search = Search { types: self, target, found: false };
        search.fold_ty(ty);
        search.found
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
        assert_eq!(types.kind(a), &TyKind::Ref { mutable: false, to: int });
    }

    #[test]
    fn error_is_the_first_type() {
        let types = Types::new();
        assert_eq!(types.kind(TyId::ERROR), &TyKind::Error);
    }

    #[test]
    fn every_primitive_has_a_name() {
        for &(prim, name) in PRIM_NAMES {
            assert_eq!(prim.name(), name);
        }
        assert!(Prim::U8.is_int() && !Prim::U8.is_float());
        assert!(Prim::F32.is_float() && !Prim::Bool.is_int());
    }
}
