use crate::syntax::symbol::Symbol;

use super::{
    def::DefId,
    intern::{InternTable, define_idx},
};

define_idx!(TyId);
define_idx!(ConstId);
define_idx!(InferId);

/// A generic parameter seen from inside the body of the item that declares it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ParamRef {
    pub owner: DefId,
    pub index: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum IntTy {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FloatTy {
    F32,
    F64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum GenericArg {
    Ty(TyId),
    Const(ConstId),
}

/// Comptime value usable as a const generic argument or enum discriminant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ConstValue {
    Int(i128),
    Bool(bool),
    Char(char),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ConstKind {
    Value(ConstValue),
    Param(ParamRef),
    Error,
}

/// One trait requirement in a `type(...)` constraint set.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Bound {
    pub trait_def: DefId,
    pub args: Vec<GenericArg>,
}

/// Comptime boolean conditions on types, evaluated at instantiation when
/// they mention generic parameters.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Predicate {
    /// `A == B` on types.
    TypeEq(TyId, TyId),
    /// `ty is constraint`, where `constraint` is a `type(...)` set.
    Satisfies { ty: TyId, constraint: TyId },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Field {
    pub name: Symbol,
    pub ty: TyId,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Variant {
    pub name: Symbol,
    pub discriminant: ConstValue,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TyKind {
    Bool,
    Int(IntTy),
    Float(FloatTy),
    Char,
    Str,
    Void,
    Never,
    /// The type of types, restricted by a constraint set. Bounds are kept
    /// sorted and deduplicated so equal sets intern to the same id.
    Type {
        bounds: Vec<Bound>,
    },

    /// `?T`
    Optional(TyId),
    /// Owned pointer `*T`.
    Ptr(TyId),
    /// `&T` or `&mut T`.
    Ref {
        mutable: bool,
        pointee: TyId,
    },
    /// `[T]`; only valid behind a pointer or reference.
    Slice(TyId),
    /// `[T; N]`
    Array {
        elem: TyId,
        len: ConstId,
    },
    /// `fn(params) -> ret`
    Fn {
        params: Vec<TyId>,
        ret: TyId,
    },

    /// Named struct, union, or enum applied to its constructor arguments.
    /// Identity is the pair; fields are computed by a separate query.
    Adt {
        def: DefId,
        args: Vec<GenericArg>,
    },
    /// Anonymous structural `struct { ... }`.
    Struct(Vec<Field>),
    /// Anonymous structural `union { ... }`.
    Union(Vec<Field>),
    /// Anonymous structural `enum(backing) { ... }`.
    Enum {
        backing: TyId,
        variants: Vec<Variant>,
    },

    /// Rigid generic parameter inside its owner's body.
    Param(ParamRef),
    /// Result of a type function applied to non-concrete arguments; known
    /// only through the function's declared result bound.
    Opaque {
        def: DefId,
        args: Vec<GenericArg>,
    },
    /// Inference variable local to one function body.
    Infer(InferId),
    Error,
}

/// Pre-interned ids for builtin types.
#[derive(Clone, Copy, Debug)]
pub struct CommonTys {
    pub bool_: TyId,
    pub i8: TyId,
    pub i16: TyId,
    pub i32: TyId,
    pub i64: TyId,
    pub u8: TyId,
    pub u16: TyId,
    pub u32: TyId,
    pub u64: TyId,
    pub f32: TyId,
    pub f64: TyId,
    pub char_: TyId,
    pub str_: TyId,
    pub void: TyId,
    pub never: TyId,
    /// Unbounded `type`.
    pub type_: TyId,
    pub error: TyId,
}

#[derive(Debug)]
pub struct TyCtxt {
    tys: InternTable<TyId, TyKind>,
    consts: InternTable<ConstId, ConstKind>,
    pub common: CommonTys,
}

impl Default for TyCtxt {
    fn default() -> Self {
        Self::new()
    }
}

impl TyCtxt {
    pub fn new() -> Self {
        let mut tys = InternTable::new();
        let common = CommonTys {
            bool_: tys.intern(TyKind::Bool),
            i8: tys.intern(TyKind::Int(IntTy::I8)),
            i16: tys.intern(TyKind::Int(IntTy::I16)),
            i32: tys.intern(TyKind::Int(IntTy::I32)),
            i64: tys.intern(TyKind::Int(IntTy::I64)),
            u8: tys.intern(TyKind::Int(IntTy::U8)),
            u16: tys.intern(TyKind::Int(IntTy::U16)),
            u32: tys.intern(TyKind::Int(IntTy::U32)),
            u64: tys.intern(TyKind::Int(IntTy::U64)),
            f32: tys.intern(TyKind::Float(FloatTy::F32)),
            f64: tys.intern(TyKind::Float(FloatTy::F64)),
            char_: tys.intern(TyKind::Char),
            str_: tys.intern(TyKind::Str),
            void: tys.intern(TyKind::Void),
            never: tys.intern(TyKind::Never),
            type_: tys.intern(TyKind::Type { bounds: Vec::new() }),
            error: tys.intern(TyKind::Error),
        };
        Self { tys, consts: InternTable::new(), common }
    }

    pub fn make(&mut self, kind: TyKind) -> TyId {
        let kind = match kind {
            TyKind::Type { mut bounds } => {
                bounds.sort();
                bounds.dedup();
                TyKind::Type { bounds }
            }
            other => other,
        };
        self.tys.intern(kind)
    }

    pub fn kind(&self, ty: TyId) -> &TyKind {
        self.tys.get(ty)
    }

    pub fn make_const(&mut self, kind: ConstKind) -> ConstId {
        self.consts.intern(kind)
    }

    pub fn const_kind(&self, id: ConstId) -> &ConstKind {
        self.consts.get(id)
    }

    pub fn int_const(&mut self, value: i128) -> ConstId {
        self.make_const(ConstKind::Value(ConstValue::Int(value)))
    }

    pub fn optional(&mut self, inner: TyId) -> TyId {
        self.make(TyKind::Optional(inner))
    }

    pub fn ptr(&mut self, pointee: TyId) -> TyId {
        self.make(TyKind::Ptr(pointee))
    }

    pub fn reference(&mut self, mutable: bool, pointee: TyId) -> TyId {
        self.make(TyKind::Ref { mutable, pointee })
    }

    pub fn slice(&mut self, elem: TyId) -> TyId {
        self.make(TyKind::Slice(elem))
    }

    pub fn array(&mut self, elem: TyId, len: ConstId) -> TyId {
        self.make(TyKind::Array { elem, len })
    }

    pub fn adt(&mut self, def: DefId, args: Vec<GenericArg>) -> TyId {
        self.make(TyKind::Adt { def, args })
    }

    pub fn param(&mut self, param: ParamRef) -> TyId {
        self.make(TyKind::Param(param))
    }

    pub fn type_bound(&mut self, bounds: Vec<Bound>) -> TyId {
        self.make(TyKind::Type { bounds })
    }

    /// Resolves a builtin type name. `int` and `uint` alias `i64` and `u64`;
    /// `float` aliases `f64`.
    pub fn builtin(&self, name: &str) -> Option<TyId> {
        let common = &self.common;
        let ty = match name {
            "bool" => common.bool_,
            "i8" => common.i8,
            "i16" => common.i16,
            "i32" => common.i32,
            "i64" | "int" => common.i64,
            "u8" => common.u8,
            "u16" => common.u16,
            "u32" => common.u32,
            "u64" | "uint" => common.u64,
            "f32" => common.f32,
            "f64" | "float" => common.f64,
            "char" => common.char_,
            "str" => common.str_,
            "void" => common.void,
            "never" => common.never,
            _ => return None,
        };
        Some(ty)
    }

    /// True when `ty` contains no generic parameters, opaque results, or
    /// inference variables, so it can be evaluated and laid out.
    pub fn is_concrete(&self, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Bool
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Char
            | TyKind::Str
            | TyKind::Void
            | TyKind::Never
            | TyKind::Error => true,
            TyKind::Type { bounds } => bounds.iter().all(|bound| self.args_concrete(&bound.args)),
            TyKind::Optional(inner) | TyKind::Ptr(inner) | TyKind::Slice(inner) => self.is_concrete(*inner),
            TyKind::Ref { pointee, .. } => self.is_concrete(*pointee),
            TyKind::Array { elem, len } => self.is_concrete(*elem) && self.const_concrete(*len),
            TyKind::Fn { params, ret } => params.iter().all(|param| self.is_concrete(*param)) && self.is_concrete(*ret),
            TyKind::Adt { args, .. } => self.args_concrete(args),
            TyKind::Struct(fields) | TyKind::Union(fields) => fields.iter().all(|field| self.is_concrete(field.ty)),
            TyKind::Enum { backing, .. } => self.is_concrete(*backing),
            TyKind::Param(_) | TyKind::Opaque { .. } | TyKind::Infer(_) => false,
        }
    }

    pub fn const_concrete(&self, id: ConstId) -> bool {
        match self.const_kind(id) {
            ConstKind::Value(_) | ConstKind::Error => true,
            ConstKind::Param(_) => false,
        }
    }

    pub fn args_concrete(&self, args: &[GenericArg]) -> bool {
        args.iter().all(|arg| match arg {
            GenericArg::Ty(ty) => self.is_concrete(*ty),
            GenericArg::Const(id) => self.const_concrete(*id),
        })
    }
}
