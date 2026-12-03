use std::collections::{BTreeMap, HashMap};

use crate::{db::Db, resolve::DefId, syntax::symbol::Symbol};

/// An interned type. Two types are equal exactly when their IDs are.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Ty(u32);

impl Ty {
    pub fn index(self) -> usize {
        self.0 as usize
    }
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

impl IntTy {
    pub fn bits(self) -> u32 {
        match self {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::I64 | IntTy::U64 => 64,
        }
    }

    pub fn signed(self) -> bool {
        matches!(self, IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64)
    }

    pub fn min(self) -> i128 {
        if self.signed() { -(1i128 << (self.bits() - 1)) } else { 0 }
    }

    pub fn max(self) -> i128 {
        if self.signed() { (1i128 << (self.bits() - 1)) - 1 } else { (1i128 << self.bits()) - 1 }
    }

    pub fn contains(self, value: i128) -> bool {
        (self.min() <= value) && (value <= self.max())
    }

    pub fn name(self) -> &'static str {
        match self {
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FloatTy {
    F32,
    F64,
}

/// A container whose representation and methods the compiler supplies.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Intrinsic {
    Vec,
    Pool,
    String,
}

/// A comptime parameter that types and constants can depend on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ConstVar {
    /// The `index`th parameter in `<...>` of a function or impl, or in `(...)`
    /// of a struct, union or trait.
    Generic { owner: DefId, index: u32 },
    /// The `index`th value parameter of a function, when it is comptime.
    Param { owner: DefId, index: u32 },
    /// A constant being inferred inside one body.
    Infer(u32),
}

/// A type being inferred inside one body. Integer and float variables stand
/// for an unsuffixed literal's type and can only become an integer or float
/// type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum InferTy {
    Var(u32),
    Int(u32),
    Float(u32),
}

impl InferTy {
    pub fn index(self) -> u32 {
        match self {
            InferTy::Var(i) | InferTy::Int(i) | InferTy::Float(i) => i,
        }
    }
}

/// An integer polynomial over comptime parameters with no zero terms, so
/// that equal polynomials have equal representations. Each monomial is a
/// sorted list of variables, repeated for powers; the constant term's
/// monomial is empty.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Poly {
    terms: BTreeMap<Vec<ConstVar>, i128>,
}

impl Poly {
    pub fn constant(value: i128) -> Poly {
        let mut terms = BTreeMap::new();
        if value != 0 {
            terms.insert(Vec::new(), value);
        }
        Poly { terms }
    }

    pub fn var(var: ConstVar) -> Poly {
        let mut terms = BTreeMap::new();
        terms.insert(vec![var], 1);
        Poly { terms }
    }

    /// The value, if the polynomial has no variables.
    pub fn as_constant(&self) -> Option<i128> {
        match self.terms.len() {
            0 => Some(0),
            1 => self.terms.get(&Vec::new()).copied(),
            _ => None,
        }
    }

    pub fn terms(&self) -> impl Iterator<Item = (&[ConstVar], i128)> {
        self.terms
            .iter()
            .map(|(monomial, &coefficient)| (monomial.as_slice(), coefficient))
    }

    fn insert(terms: &mut BTreeMap<Vec<ConstVar>, i128>, monomial: Vec<ConstVar>, coefficient: i128) -> Option<()> {
        let entry = terms.entry(monomial).or_insert(0);
        *entry = entry.checked_add(coefficient)?;
        terms.retain(|_, c| *c != 0);
        Some(())
    }

    /// `None` when a coefficient overflows `i128`.
    pub fn add(&self, other: &Poly) -> Option<Poly> {
        let mut terms = self.terms.clone();
        for (monomial, &coefficient) in &other.terms {
            Self::insert(&mut terms, monomial.clone(), coefficient)?;
        }
        Some(Poly { terms })
    }

    pub fn neg(&self) -> Option<Poly> {
        let mut terms = BTreeMap::new();
        for (monomial, &coefficient) in &self.terms {
            terms.insert(monomial.clone(), coefficient.checked_neg()?);
        }
        Some(Poly { terms })
    }

    pub fn sub(&self, other: &Poly) -> Option<Poly> {
        self.add(&other.neg()?)
    }

    pub fn mul(&self, other: &Poly) -> Option<Poly> {
        let mut terms = BTreeMap::new();
        for (left, &a) in &self.terms {
            for (right, &b) in &other.terms {
                let mut monomial: Vec<ConstVar> = left.iter().chain(right.iter()).copied().collect();
                monomial.sort();
                Self::insert(&mut terms, monomial, a.checked_mul(b)?)?;
            }
        }
        Some(Poly { terms })
    }

    /// Replaces variables for which `replace` returns a polynomial.
    pub fn substitute(&self, replace: &impl Fn(ConstVar) -> Option<Poly>) -> Option<Poly> {
        let mut out = Poly::default();
        for (monomial, &coefficient) in &self.terms {
            let mut product = Poly::constant(coefficient);
            for &var in monomial {
                let factor = replace(var).unwrap_or_else(|| Poly::var(var));
                product = product.mul(&factor)?;
            }
            out = out.add(&product)?;
        }
        Some(out)
    }
}

/// A compile-time value that can appear in a type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Const {
    Int(Poly),
    Bool(bool),
    Char(char),
    /// The `variant`th variant of the plain enum `def`.
    Enum {
        def: DefId,
        variant: u32,
    },
    /// A `bool`, `char` or enum parameter whose value is not known.
    Param(ConstVar),
    Error,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum GenericArg {
    Type(Ty),
    Const(Const),
}

/// A trait applied to arguments, as in `Show(A)`, with fixed associated
/// constants such as `Output = R` in `fn(A): R`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TraitRef {
    pub def: DefId,
    pub args: Vec<GenericArg>,
    pub bindings: Vec<(Symbol, Ty)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FieldTy {
    /// `None` for a positional field.
    pub name: Option<Symbol>,
    pub ty: Ty,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TyKind {
    Bool,
    Char,
    Void,
    Never,
    Int(IntTy),
    Float(FloatTy),
    /// The unsized UTF-8 string slice behind `&str`.
    Str,
    /// `any(Traits...)`, unsized.
    Dyn(Vec<TraitRef>),
    /// A named struct, union or enum applied to its arguments.
    Adt {
        def: DefId,
        args: Vec<GenericArg>,
    },
    Intrinsic {
        kind: Intrinsic,
        args: Vec<Ty>,
    },
    /// `*T`
    Owned(Ty),
    /// `*raw T`
    Raw(Ty),
    /// `&T`
    Ref(Ty),
    /// `&mut T`
    RefMut(Ty),
    /// `&static T`
    RefStatic(Ty),
    /// `?T`
    Optional(Ty),
    /// `[T; N]`
    Array(Ty, Const),
    /// `[T]`, unsized.
    Slice(Ty),
    Fn {
        params: Vec<Ty>,
        ret: Ty,
    },
    /// `struct { ... }`: all fields named, or all positional.
    Struct(Vec<FieldTy>),
    /// `union { ... }`; a field written without a type has type `void`.
    Union(Vec<FieldTy>),
    /// `enum(B) { ... }` with each variant's value.
    Enum {
        backing: IntTy,
        variants: Vec<(Symbol, i128)>,
    },
    /// `type`, or `type(Traits...)`: the type of types with these bounds.
    Type(Vec<TraitRef>),
    /// A type parameter.
    Param(ConstVar),
    /// `Self` inside the trait `def`.
    TraitSelf(DefId),
    /// `base::name`, an associated constant of `base` whose value is a type.
    Projection {
        base: Ty,
        name: Symbol,
    },
    /// The anonymous type of the `index`th closure in `owner`'s body.
    Closure {
        owner: DefId,
        index: u32,
        params: Vec<Ty>,
        ret: Ty,
        captures: Vec<Ty>,
    },
    Infer(InferTy),
    /// Stands in for a type that failed to lower.
    Error,
}

#[derive(Default)]
pub struct TyInterner {
    map: HashMap<TyKind, Ty>,
    kinds: Vec<TyKind>,
}

impl TyInterner {
    pub fn intern(&mut self, kind: TyKind) -> Ty {
        if let Some(&ty) = self.map.get(&kind) {
            return ty;
        }
        let ty = Ty(self.kinds.len() as u32);
        self.kinds.push(kind.clone());
        self.map.insert(kind, ty);
        ty
    }

    pub fn kind(&self, ty: Ty) -> &TyKind {
        &self.kinds[ty.index()]
    }
}

// Replaces parts of a type during `Db::fold_ty`. Returning `None` keeps
/// folding into the type's parts.
pub trait TyFolder {
    fn ty(&mut self, db: &mut Db, ty: Ty) -> Option<Ty>;

    fn konst(&mut self, db: &mut Db, value: &Const) -> Option<Const> {
        let _ = (db, value);
        None
    }
}

/// What to replace while substituting into a type.
#[derive(Clone, Debug, Default)]
pub struct Subst {
    pub vars: HashMap<ConstVar, GenericArg>,
    /// Replaces `Self` of a trait.
    pub trait_self: Option<(DefId, Ty)>,
    /// Replaces `Self::name` of that trait, after `trait_self` is applied.
    pub projections: HashMap<Symbol, Ty>,
}

impl Subst {
    pub fn is_empty(&self) -> bool {
        self.vars.is_empty() && self.trait_self.is_none() && self.projections.is_empty()
    }
}

impl Db {
    pub fn intern_ty(&mut self, kind: TyKind) -> Ty {
        self.types.intern(kind)
    }

    pub fn ty(&self, ty: Ty) -> &TyKind {
        self.types.kind(ty)
    }

    pub fn error_ty(&mut self) -> Ty {
        self.intern_ty(TyKind::Error)
    }

    pub fn subst_ty(&mut self, ty: Ty, subst: &Subst) -> Ty {
        if subst.is_empty() {
            return ty;
        }
        let kind = self.ty(ty).clone();
        let kind = match kind {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Void
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Enum { .. }
            | TyKind::Infer(_)
            | TyKind::Error => return ty,
            TyKind::Param(var) => {
                return match subst.vars.get(&var) {
                    Some(GenericArg::Type(replacement)) => *replacement,
                    _ => ty,
                };
            }
            TyKind::TraitSelf(def) => {
                return match subst.trait_self {
                    Some((trait_def, replacement)) if trait_def == def => replacement,
                    _ => ty,
                };
            }
            TyKind::Projection { base, name } => {
                if let TyKind::TraitSelf(def) = self.ty(base)
                    && subst.trait_self.is_some_and(|(trait_def, _)| trait_def == *def)
                    && let Some(&replacement) = subst.projections.get(&name)
                {
                    return replacement;
                }
                TyKind::Projection { base: self.subst_ty(base, subst), name }
            }
            TyKind::Dyn(bounds) => TyKind::Dyn(bounds.iter().map(|b| self.subst_trait_ref(b, subst)).collect()),
            TyKind::Type(bounds) => TyKind::Type(bounds.iter().map(|b| self.subst_trait_ref(b, subst)).collect()),
            TyKind::Adt { def, args } => TyKind::Adt { def, args: self.subst_args(&args, subst) },
            TyKind::Intrinsic { kind, args } => TyKind::Intrinsic {
                kind,
                args: args.iter().map(|&a| self.subst_ty(a, subst)).collect(),
            },
            TyKind::Owned(inner) => TyKind::Owned(self.subst_ty(inner, subst)),
            TyKind::Raw(inner) => TyKind::Raw(self.subst_ty(inner, subst)),
            TyKind::Ref(inner) => TyKind::Ref(self.subst_ty(inner, subst)),
            TyKind::RefMut(inner) => TyKind::RefMut(self.subst_ty(inner, subst)),
            TyKind::RefStatic(inner) => TyKind::RefStatic(self.subst_ty(inner, subst)),
            TyKind::Optional(inner) => TyKind::Optional(self.subst_ty(inner, subst)),
            TyKind::Slice(inner) => TyKind::Slice(self.subst_ty(inner, subst)),
            TyKind::Array(elem, len) => TyKind::Array(self.subst_ty(elem, subst), self.subst_const(&len, subst)),
            TyKind::Fn { params, ret } => TyKind::Fn {
                params: params.iter().map(|&p| self.subst_ty(p, subst)).collect(),
                ret: self.subst_ty(ret, subst),
            },
            TyKind::Struct(fields) => TyKind::Struct(self.subst_fields(&fields, subst)),
            TyKind::Union(fields) => TyKind::Union(self.subst_fields(&fields, subst)),
            TyKind::Closure { owner, index, params, ret, captures } => TyKind::Closure {
                owner,
                index,
                params: params.iter().map(|&p| self.subst_ty(p, subst)).collect(),
                ret: self.subst_ty(ret, subst),
                captures: captures.iter().map(|&c| self.subst_ty(c, subst)).collect(),
            },
        };
        self.intern_ty(kind)
    }

    /// Rebuilds `ty` bottom-up, letting `folder` replace any type or
    /// constant first.
    pub fn fold_ty(&mut self, ty: Ty, folder: &mut dyn TyFolder) -> Ty {
        if let Some(replacement) = folder.ty(self, ty) {
            return replacement;
        }
        let kind = match self.ty(ty).clone() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Void
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Enum { .. }
            | TyKind::Param(_)
            | TyKind::TraitSelf(_)
            | TyKind::Infer(_)
            | TyKind::Error => return ty,
            TyKind::Dyn(bounds) => TyKind::Dyn(bounds.iter().map(|b| self.fold_trait_ref(b, folder)).collect()),
            TyKind::Type(bounds) => TyKind::Type(bounds.iter().map(|b| self.fold_trait_ref(b, folder)).collect()),
            TyKind::Adt { def, args } => TyKind::Adt { def, args: self.fold_args(&args, folder) },
            TyKind::Intrinsic { kind, args } => TyKind::Intrinsic {
                kind,
                args: args.iter().map(|&a| self.fold_ty(a, folder)).collect(),
            },
            TyKind::Owned(inner) => TyKind::Owned(self.fold_ty(inner, folder)),
            TyKind::Raw(inner) => TyKind::Raw(self.fold_ty(inner, folder)),
            TyKind::Ref(inner) => TyKind::Ref(self.fold_ty(inner, folder)),
            TyKind::RefMut(inner) => TyKind::RefMut(self.fold_ty(inner, folder)),
            TyKind::RefStatic(inner) => TyKind::RefStatic(self.fold_ty(inner, folder)),
            TyKind::Optional(inner) => TyKind::Optional(self.fold_ty(inner, folder)),
            TyKind::Slice(inner) => TyKind::Slice(self.fold_ty(inner, folder)),
            TyKind::Array(elem, len) => TyKind::Array(self.fold_ty(elem, folder), self.fold_const(&len, folder)),
            TyKind::Fn { params, ret } => TyKind::Fn {
                params: params.iter().map(|&p| self.fold_ty(p, folder)).collect(),
                ret: self.fold_ty(ret, folder),
            },
            TyKind::Struct(fields) => TyKind::Struct(
                fields
                    .iter()
                    .map(|f| FieldTy { name: f.name, ty: self.fold_ty(f.ty, folder) })
                    .collect(),
            ),
            TyKind::Union(fields) => TyKind::Union(
                fields
                    .iter()
                    .map(|f| FieldTy { name: f.name, ty: self.fold_ty(f.ty, folder) })
                    .collect(),
            ),
            TyKind::Projection { base, name } => TyKind::Projection { base: self.fold_ty(base, folder), name },
            TyKind::Closure { owner, index, params, ret, captures } => TyKind::Closure {
                owner,
                index,
                params: params.iter().map(|&p| self.fold_ty(p, folder)).collect(),
                ret: self.fold_ty(ret, folder),
                captures: captures.iter().map(|&c| self.fold_ty(c, folder)).collect(),
            },
        };
        self.intern_ty(kind)
    }

    pub fn fold_const(&mut self, value: &Const, folder: &mut dyn TyFolder) -> Const {
        folder.konst(self, value).unwrap_or_else(|| value.clone())
    }

    pub fn fold_args(&mut self, args: &[GenericArg], folder: &mut dyn TyFolder) -> Vec<GenericArg> {
        args.iter()
            .map(|arg| match arg {
                GenericArg::Type(ty) => GenericArg::Type(self.fold_ty(*ty, folder)),
                GenericArg::Const(c) => GenericArg::Const(self.fold_const(c, folder)),
            })
            .collect()
    }

    pub fn fold_trait_ref(&mut self, trait_ref: &TraitRef, folder: &mut dyn TyFolder) -> TraitRef {
        TraitRef {
            def: trait_ref.def,
            args: self.fold_args(&trait_ref.args, folder),
            bindings: trait_ref
                .bindings
                .iter()
                .map(|&(name, ty)| (name, self.fold_ty(ty, folder)))
                .collect(),
        }
    }

    fn subst_fields(&mut self, fields: &[FieldTy], subst: &Subst) -> Vec<FieldTy> {
        fields
            .iter()
            .map(|f| FieldTy { name: f.name, ty: self.subst_ty(f.ty, subst) })
            .collect()
    }

    pub fn subst_args(&mut self, args: &[GenericArg], subst: &Subst) -> Vec<GenericArg> {
        args.iter()
            .map(|arg| match arg {
                GenericArg::Type(ty) => GenericArg::Type(self.subst_ty(*ty, subst)),
                GenericArg::Const(c) => GenericArg::Const(self.subst_const(c, subst)),
            })
            .collect()
    }

    pub fn subst_trait_ref(&mut self, trait_ref: &TraitRef, subst: &Subst) -> TraitRef {
        TraitRef {
            def: trait_ref.def,
            args: self.subst_args(&trait_ref.args, subst),
            bindings: trait_ref
                .bindings
                .iter()
                .map(|&(name, ty)| (name, self.subst_ty(ty, subst)))
                .collect(),
        }
    }

    pub fn subst_const(&mut self, value: &Const, subst: &Subst) -> Const {
        match value {
            Const::Int(poly) => {
                let replace = |var: ConstVar| match subst.vars.get(&var) {
                    Some(GenericArg::Const(Const::Int(p))) => Some(p.clone()),
                    _ => None,
                };
                if poly.terms().any(|(m, _)| {
                    m.iter()
                        .any(|&v| matches!(subst.vars.get(&v), Some(GenericArg::Const(Const::Error))))
                }) {
                    return Const::Error;
                }
                poly.substitute(&replace).map_or(Const::Error, Const::Int)
            }
            Const::Param(var) => match subst.vars.get(var) {
                Some(GenericArg::Const(replacement)) => replacement.clone(),
                _ => value.clone(),
            },
            Const::Bool(_) | Const::Char(_) | Const::Enum { .. } | Const::Error => value.clone(),
        }
    }

    /// Renders a type as it would be written in source.
    pub fn display_ty(&self, ty: Ty) -> String {
        let join = |items: Vec<String>| items.join(", ");
        match self.ty(ty) {
            TyKind::Bool => "bool".to_string(),
            TyKind::Char => "char".to_string(),
            TyKind::Void => "void".to_string(),
            TyKind::Never => "never".to_string(),
            TyKind::Int(int) => int.name().to_string(),
            TyKind::Float(FloatTy::F32) => "f32".to_string(),
            TyKind::Float(FloatTy::F64) => "f64".to_string(),
            TyKind::Str => "str".to_string(),
            TyKind::Dyn(bounds) if bounds.is_empty() => "any".to_string(),
            TyKind::Dyn(bounds) => format!(
                "any({})",
                join(bounds.iter().map(|b| self.display_trait_ref(b)).collect())
            ),
            TyKind::Adt { def, args } => {
                let name = self.def_name(*def);
                if args.is_empty() {
                    name
                } else {
                    format!("{name}({})", join(args.iter().map(|a| self.display_arg(a)).collect()))
                }
            }
            TyKind::Intrinsic { kind, args } => {
                let name = match kind {
                    Intrinsic::Vec => "Vec",
                    Intrinsic::Pool => "Pool",
                    Intrinsic::String => "String",
                };
                if args.is_empty() {
                    name.to_string()
                } else {
                    format!("{name}({})", join(args.iter().map(|&a| self.display_ty(a)).collect()))
                }
            }
            TyKind::Owned(inner) => format!("*{}", self.display_ty(*inner)),
            TyKind::Raw(inner) => format!("*raw {}", self.display_ty(*inner)),
            TyKind::Ref(inner) => format!("&{}", self.display_ty(*inner)),
            TyKind::RefMut(inner) => format!("&mut {}", self.display_ty(*inner)),
            TyKind::RefStatic(inner) => format!("&static {}", self.display_ty(*inner)),
            TyKind::Optional(inner) => format!("?{}", self.display_ty(*inner)),
            TyKind::Array(elem, len) => format!("[{}; {}]", self.display_ty(*elem), self.display_const(len)),
            TyKind::Slice(inner) => format!("[{}]", self.display_ty(*inner)),
            TyKind::Fn { params, ret } => {
                let params = join(params.iter().map(|&p| self.display_ty(p)).collect());
                match self.ty(*ret) {
                    TyKind::Void => format!("fn({params})"),
                    _ => format!("fn({params}): {}", self.display_ty(*ret)),
                }
            }
            TyKind::Struct(fields) => format!("struct {{ {} }}", self.display_fields(fields)),
            TyKind::Union(fields) => format!("union {{ {} }}", self.display_fields(fields)),
            TyKind::Enum { backing, variants } => {
                let variants = join(
                    variants
                        .iter()
                        .map(|(name, value)| format!("{} = {value}", self.name(*name)))
                        .collect(),
                );
                format!("enum({}) {{ {variants} }}", backing.name())
            }
            TyKind::Type(bounds) if bounds.is_empty() => "type".to_string(),
            TyKind::Type(bounds) => format!(
                "type({})",
                join(bounds.iter().map(|b| self.display_trait_ref(b)).collect())
            ),
            TyKind::Param(var) => self.display_var(*var),
            TyKind::TraitSelf(_) => "Self".to_string(),
            TyKind::Projection { base, name } => format!("{}::{}", self.display_ty(*base), self.name(*name)),
            TyKind::Closure { params, ret, .. } => {
                let params = join(params.iter().map(|&p| self.display_ty(p)).collect());
                format!("closure({params}): {}", self.display_ty(*ret))
            }
            TyKind::Infer(InferTy::Var(_)) => "_".to_string(),
            TyKind::Infer(InferTy::Int(_)) => "{integer}".to_string(),
            TyKind::Infer(InferTy::Float(_)) => "{float}".to_string(),
            TyKind::Error => "{error}".to_string(),
        }
    }

    fn display_fields(&self, fields: &[FieldTy]) -> String {
        fields
            .iter()
            .map(|field| match field.name {
                Some(name) => format!("{}: {}", self.name(name), self.display_ty(field.ty)),
                None => self.display_ty(field.ty),
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub fn display_trait_ref(&self, trait_ref: &TraitRef) -> String {
        let mut out = self.def_name(trait_ref.def);
        let mut parts: Vec<String> = trait_ref.args.iter().map(|a| self.display_arg(a)).collect();
        parts.extend(
            trait_ref
                .bindings
                .iter()
                .map(|&(name, ty)| format!("{} = {}", self.name(name), self.display_ty(ty))),
        );
        if !parts.is_empty() {
            out.push_str(&format!("({})", parts.join(", ")));
        }
        out
    }

    pub fn display_arg(&self, arg: &GenericArg) -> String {
        match arg {
            GenericArg::Type(ty) => self.display_ty(*ty),
            GenericArg::Const(value) => self.display_const(value),
        }
    }

    pub fn display_const(&self, value: &Const) -> String {
        match value {
            Const::Int(poly) => {
                // Variable terms first, in monomial order, then the constant.
                let mut terms: Vec<(i128, String)> = Vec::new();
                let mut constant = None;
                for (monomial, coefficient) in poly.terms() {
                    if monomial.is_empty() {
                        constant = Some(coefficient);
                        continue;
                    }
                    let vars = monomial
                        .iter()
                        .map(|&v| self.display_var(v))
                        .collect::<Vec<_>>()
                        .join(" * ");
                    let term = match coefficient.unsigned_abs() {
                        1 => vars,
                        c => format!("{c} * {vars}"),
                    };
                    terms.push((coefficient, term));
                }
                if let Some(c) = constant {
                    terms.push((c, c.unsigned_abs().to_string()));
                }
                let mut out = String::new();
                for (index, (coefficient, term)) in terms.iter().enumerate() {
                    match (index, *coefficient < 0) {
                        (0, true) => out.push('-'),
                        (0, false) => {}
                        (_, true) => out.push_str(" - "),
                        (_, false) => out.push_str(" + "),
                    }
                    out.push_str(term);
                }
                if out.is_empty() { "0".to_string() } else { out }
            }
            Const::Bool(b) => b.to_string(),
            Const::Char(c) => format!("{c:?}"),
            Const::Enum { def, variant } => {
                let name = self
                    .adt_peek(*def)
                    .and_then(|adt| adt.variants.get(*variant as usize).map(|v| v.name));
                match name {
                    Some(name) => format!("{}::{}", self.def_name(*def), self.name(name)),
                    None => format!("{}::#{variant}", self.def_name(*def)),
                }
            }
            Const::Param(var) => self.display_var(*var),
            Const::Error => "{error}".to_string(),
        }
    }

    fn display_var(&self, var: ConstVar) -> String {
        match var {
            ConstVar::Generic { owner, index } => {
                let generics = self.generics_peek(owner);
                match generics.and_then(|g| g.params.get(index as usize).map(|p| p.name)) {
                    Some(name) => self.name(name).to_string(),
                    None => format!("{}#{index}", self.def_name(owner)),
                }
            }
            ConstVar::Param { owner, index } => match self.param_name_peek(owner, index) {
                Some(name) => self.name(name).to_string(),
                None => format!("{}#param{index}", self.def_name(owner)),
            },
            ConstVar::Infer(_) => "_".to_string(),
        }
    }

    /// The definition's own name, or `impl` for an impl.
    pub fn def_name(&self, def: DefId) -> String {
        match self.def(def).name {
            Some(name) => self.name(name).to_string(),
            None => "impl".to_string(),
        }
    }
}
