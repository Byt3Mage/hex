//! The signatures of items: generic parameters, function signatures, the
//! fields of structs and unions, enum variants, traits and impl headers.
//! Each is one query on `Db`, computed once per definition from its AST.
//!
//! These queries only describe items. Whether an impl's methods match its
//! trait, and whether impls overlap, are checked with the traits.

use std::{collections::HashSet, rc::Rc};

use super::{
    errors::SemaErrorKind,
    lower_ty::Lower,
    poly::Poly,
    tables::attributes::{self, Attrs},
    ty::{Arg, Field, GenericId, Prim, TraitRef, TyId, TyKind},
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind, Res},
    syntax::{ast::*, symbol::Symbol},
};

// -------------------------------------------------------------------------
// Query results

/// The generic parameters a definition declares itself: `<...>` of a
/// function or impl, `(...)` of a struct, union or trait. A trait's `Self`
/// is not listed; it is `GenericId::SELF`.
#[derive(Debug, Default)]
pub struct Generics {
    pub params: Vec<GenericParam>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Debug)]
pub struct GenericParam {
    pub name: Symbol,
    pub kind: ParamKind,
}

#[derive(Debug)]
pub enum ParamKind {
    /// `T`, `T: type` or `T: type(Ord)`, with the bounds from the parameter
    /// and from `where` predicates.
    Type { bounds: Vec<TraitRef> },
    /// `N: int`: a value parameter and its type.
    Value(TyId),
}

#[derive(Debug)]
pub struct FnSig {
    pub params: Vec<TyId>,
    pub ret: TyId,
    pub attrs: Attrs,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Debug)]
pub struct Adt {
    pub kind: AdtKind,
    pub attrs: Attrs,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Debug)]
pub enum AdtKind {
    Struct(Vec<(Field, TyId)>),
    Union(Vec<(Field, TyId)>),
    Enum {
        backing: TyId,
        variants: Vec<(Symbol, i64)>,
    },
}

#[derive(Debug, Default)]
pub struct TraitDef {
    /// The traits after `is`.
    pub supers: Vec<TraitRef>,
    pub methods: Vec<DefId>,
    /// The `const` items, including associated types (`const Output: type`).
    pub consts: Vec<DefId>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Debug)]
pub struct ImplHeader {
    /// True for `impl T { ... }`, false for `impl Trait for T { ... }`.
    pub inherent: bool,
    /// The trait implemented; `None` for an inherent impl, or when the
    /// trait could not be lowered and was reported.
    pub trait_ref: Option<TraitRef>,
    pub self_ty: TyId,
    pub diagnostics: Vec<Diagnostic>,
}

/// The type an associated-type `const` stands for: the value of
/// `const Output: type = T;` in an impl, or a trait's default.
#[derive(Debug)]
pub struct AssocTy {
    pub ty: Option<TyId>,
    pub diagnostics: Vec<Diagnostic>,
}

// -------------------------------------------------------------------------
// Queries

pub fn generics(db: &mut Db, def: DefId) -> Rc<Generics> {
    let mut lower = Lower::new(db, def);
    let parsed = lower.ast();
    let Some(item) = lower.db.def(def).item else {
        return Rc::default();
    };
    let (params, preds): (Vec<(Ident, Option<ExprId>)>, &[ExprId]) = match &parsed.ast[item].kind {
        ItemKind::Fn(decl) => (decl.generics.iter().map(|g| (g.name, g.kind)).collect(), &decl.preds),
        ItemKind::Impl(decl) => (decl.generics.iter().map(|g| (g.name, g.kind)).collect(), &decl.preds),
        ItemKind::Struct(decl) | ItemKind::Union(decl) => {
            (decl.params.iter().map(|p| (p.name, Some(p.ty))).collect(), &decl.preds)
        }
        ItemKind::Trait(decl) => (decl.params.iter().map(|p| (p.name, Some(p.ty))).collect(), &decl.preds),
        _ => return Rc::default(),
    };
    let mut out: Vec<GenericParam> = Vec::with_capacity(params.len());
    for (name, kind) in params {
        let kind = param_kind(&mut lower, kind);
        out.push(GenericParam { name: name.name, kind });
    }
    for &pred in preds {
        add_predicate(&mut lower, &mut out, pred);
    }
    Rc::new(Generics { params: out, diagnostics: lower.diagnostics })
}

pub fn fn_sig(db: &mut Db, def: DefId) -> Rc<FnSig> {
    let mut lower = Lower::new(db, def);
    let parsed = lower.ast();
    let item = &parsed.ast[lower.db.def(def).item.expect("functions are items")];
    let ItemKind::Fn(decl) = &item.kind else { unreachable!("fn_sig is asked only for functions") };
    let mut params = Vec::with_capacity(decl.params.len());
    for param in &decl.params {
        let is_type_param = param
            .ty
            .is_some_and(|ty| matches!(parsed.ast[ty].kind, ExprKind::TypeType { .. }));
        if param.comptime || is_type_param {
            lower.error(
                param.span,
                SemaErrorKind::NeedsComptime { what: "a comptime parameter" },
            );
            params.push(TyId::ERROR);
            continue;
        }
        // The parser reports a parameter without a type.
        params.push(param.ty.map_or(TyId::ERROR, |ty| lower.ty(ty)));
    }
    let ret = match decl.ret {
        Some(ret) => lower.ty(ret),
        None => lower.db.types.prim(Prim::Void),
    };
    let attrs = attributes::check(&mut lower, item, DefKind::Fn, "a function");
    let in_trait = lower
        .db
        .def(def)
        .parent
        .is_some_and(|p| lower.db.def(p).kind == DefKind::Trait);
    let span = decl.name.span;
    match (decl.body.is_some(), attrs.body_supplied) {
        (true, true) => lower.error(span, SemaErrorKind::UnexpectedBody),
        (false, false) if !in_trait => lower.error(span, SemaErrorKind::MissingBody),
        _ => {}
    }
    Rc::new(FnSig { params, ret, attrs, diagnostics: lower.diagnostics })
}

pub fn adt(db: &mut Db, def: DefId) -> Rc<Adt> {
    let mut lower = Lower::new(db, def);
    let parsed = lower.ast();
    let item = &parsed.ast[lower.db.def(def).item.expect("types are items")];
    let (kind, def_kind, what) = match &item.kind {
        ItemKind::Struct(decl) => (AdtKind::Struct(lower.fields(&decl.fields)), DefKind::Struct, "a struct"),
        ItemKind::Union(decl) => (AdtKind::Union(lower.fields(&decl.fields)), DefKind::Union, "a union"),
        ItemKind::Enum(decl) => {
            let (backing, variants) = lower.enum_parts(decl.backing, &decl.variants);
            (AdtKind::Enum { backing, variants }, DefKind::Enum, "an enum")
        }
        _ => unreachable!("adt is asked only for structs, unions and enums"),
    };
    let attrs = attributes::check(&mut lower, item, def_kind, what);
    Rc::new(Adt { kind, attrs, diagnostics: lower.diagnostics })
}

pub fn trait_def(db: &mut Db, def: DefId) -> Rc<TraitDef> {
    let mut lower = Lower::new(db, def);
    let parsed = lower.ast();
    let item = &parsed.ast[lower.db.def(def).item.expect("traits are items")];
    let ItemKind::Trait(decl) = &item.kind else { unreachable!("trait_def is asked only for traits") };
    let supers = match decl.supers {
        Some(expr) => match &parsed.ast[expr].kind {
            ExprKind::TypeType { bounds } => lower.bounds(bounds.as_deref().unwrap_or(&[])),
            _ => lower.trait_ref(expr).into_iter().collect(),
        },
        None => Vec::new(),
    };
    attributes::check(&mut lower, item, DefKind::Trait, "a trait");
    let children = children(lower.db, def);
    let of_kind = |db: &Db, kind| children.iter().copied().filter(|&c| db.def(c).kind == kind).collect();
    let methods = of_kind(lower.db, DefKind::Fn);
    let consts = of_kind(lower.db, DefKind::Const);
    Rc::new(TraitDef {
        supers,
        methods,
        consts,
        diagnostics: lower.diagnostics,
    })
}

pub fn impl_header(db: &mut Db, def: DefId) -> Rc<ImplHeader> {
    let mut lower = Lower::new(db, def);
    lower.in_impl_header = true;
    let parsed = lower.ast();
    let item = &parsed.ast[lower.db.def(def).item.expect("impls are items")];
    let ItemKind::Impl(decl) = &item.kind else { unreachable!("impl_header is asked only for impls") };
    let trait_ref = decl.trait_ref.and_then(|t| lower.trait_ref(t));
    let self_ty = lower.ty(decl.self_ty);
    let param_count = lower.db.generics(def).params.len();
    if !head_is_simple(lower.db, def, self_ty, param_count) {
        let span = parsed.ast[decl.self_ty].span;
        lower.error(span, SemaErrorKind::ImplHeadNotSimple);
    }
    attributes::check(&mut lower, item, DefKind::Impl, "an impl");
    Rc::new(ImplHeader {
        inherent: decl.trait_ref.is_none(),
        trait_ref,
        self_ty,
        diagnostics: lower.diagnostics,
    })
}

pub fn assoc_ty(db: &mut Db, def: DefId) -> Rc<AssocTy> {
    let mut lower = Lower::new(db, def);
    let parsed = lower.ast();
    let item = &parsed.ast[lower.db.def(def).item.expect("constants are items")];
    let ItemKind::Const(decl) = &item.kind else {
        unreachable!("assoc_ty is asked only for constants")
    };
    let ty = decl.value.map(|value| lower.ty(value));
    Rc::new(AssocTy { ty, diagnostics: lower.diagnostics })
}

// -------------------------------------------------------------------------
// Generic parameters

/// The kind of one generic parameter from what follows its `:`. Nothing,
/// `type` or `type(...)` make a type parameter; anything else is the type
/// of a value parameter, which must be an integer, `bool`, `char` or a
/// plain enum, because values of a type's arguments must compare exactly.
fn param_kind(lower: &mut Lower, kind: Option<ExprId>) -> ParamKind {
    let Some(kind) = kind else {
        return ParamKind::Type { bounds: Vec::new() };
    };
    let parsed = lower.ast();
    if let ExprKind::TypeType { bounds } = &parsed.ast[kind].kind {
        return ParamKind::Type {
            bounds: lower.bounds(bounds.as_deref().unwrap_or(&[])),
        };
    }
    let ty = lower.ty(kind);
    let allowed = match lower.db.types.kind(ty) {
        TyKind::Prim(prim) => prim.is_int() || matches!(prim, Prim::Bool | Prim::Char),
        TyKind::Named { def, .. } => lower.db.def(*def).kind == DefKind::Enum,
        TyKind::Error => true,
        _ => false,
    };
    if !allowed {
        lower.error(parsed.ast[kind].span, SemaErrorKind::BadValueParam);
    }
    ParamKind::Value(ty)
}

/// Adds the bounds of `where T is type(...)` to `T`, which must be one of
/// the definition's own type parameters.
fn add_predicate(lower: &mut Lower, params: &mut [GenericParam], pred: ExprId) {
    let parsed = lower.ast();
    let resolution = lower.db.resolve_def(lower.owner);
    if let ExprKind::Is { lhs, rhs } = parsed.ast[pred].kind
        && let ExprKind::TypeType { bounds } = &parsed.ast[rhs].kind
        && let Some(&Res::Generic { owner, index }) = resolution.names.get(&lhs)
        && owner == lower.owner
        && let Some(GenericParam { kind: ParamKind::Type { .. }, .. }) = params.get(index as usize)
    {
        let new = lower.bounds(bounds.as_deref().unwrap_or(&[]));
        if let ParamKind::Type { bounds } = &mut params[index as usize].kind {
            bounds.extend(new);
        }
        return;
    }
    lower.error(parsed.ast[pred].span, SemaErrorKind::BadPredicate);
}

/// Whether the generic parameter `param` is a type parameter, read straight
/// from the AST so it can be asked while `generics` is still being computed.
pub fn param_is_type(db: &mut Db, param: GenericId) -> bool {
    if param.index == GenericId::SELF {
        return true;
    }
    let data = db.def(param.owner).clone();
    let parsed = db.file_ast(data.file);
    let Some(item) = data.item else { return true };
    let kind = match &parsed.ast[item].kind {
        ItemKind::Fn(decl) => decl.generics.get(param.index as usize).and_then(|g| g.kind),
        ItemKind::Impl(decl) => decl.generics.get(param.index as usize).and_then(|g| g.kind),
        ItemKind::Struct(decl) | ItemKind::Union(decl) => decl.params.get(param.index as usize).map(|p| p.ty),
        ItemKind::Trait(decl) => decl.params.get(param.index as usize).map(|p| p.ty),
        _ => None,
    };
    kind.is_none_or(|kind| matches!(parsed.ast[kind].kind, ExprKind::TypeType { .. }))
}

/// The name of a generic parameter, for messages.
pub fn param_name(db: &mut Db, param: GenericId) -> String {
    if param.index == GenericId::SELF {
        return "Self".to_string();
    }
    let generics = db.generics(param.owner);
    match generics.params.get(param.index as usize) {
        Some(p) => db.name(p.name).to_string(),
        None => "_".to_string(),
    }
}

/// A definition's own parameters as arguments: the `T, N` in the type
/// `Grid(T, N)` that `Self` stands for inside `Grid`.
pub fn own_args(db: &mut Db, owner: DefId) -> Vec<Arg> {
    let generics = db.generics(owner);
    (0..generics.params.len())
        .map(|index| {
            let param = GenericId { owner, index: index as u32 };
            match generics.params[index].kind {
                ParamKind::Type { .. } => Arg::Ty(db.types.intern(TyKind::Param(param))),
                ParamKind::Value(_) => Arg::Value(Poly::param(param)),
            }
        })
        .collect()
}

/// The traits that bound a type parameter. A trait's `Self` is bounded by
/// the trait itself.
pub fn param_bounds(db: &mut Db, param: GenericId) -> Vec<TraitRef> {
    if param.index == GenericId::SELF {
        let args = own_args(db, param.owner);
        return vec![TraitRef {
            def: param.owner,
            args: args.into(),
            assoc: Box::new([]),
        }];
    }
    let generics = db.generics(param.owner);
    match generics.params.get(param.index as usize).map(|p| &p.kind) {
        Some(ParamKind::Type { bounds }) => bounds.clone(),
        _ => Vec::new(),
    }
}

// -------------------------------------------------------------------------
// Members

/// The definitions declared directly inside `parent`, such as a trait's
/// methods or an impl's constants, in source order.
pub fn children(db: &mut Db, parent: DefId) -> Vec<DefId> {
    let package = db.def(parent).package;
    let items = db.package_items(package);
    items
        .defs
        .iter()
        .copied()
        .filter(|&d| db.def(d).parent == Some(parent))
        .collect()
}

/// The member of `parent` with this name and kind.
pub fn child_named(db: &mut Db, parent: DefId, name: Symbol, kind: DefKind) -> Option<DefId> {
    children(db, parent)
        .into_iter()
        .find(|&c| db.def(c).kind == kind && db.def(c).name == Some(name))
}

/// The associated type named `name` in any of `bounds` or their
/// supertraits: a `const name: type` declared in the trait.
pub fn find_assoc(db: &mut Db, bounds: &[TraitRef], name: Symbol) -> Option<DefId> {
    let mut queue: Vec<DefId> = bounds.iter().map(|b| b.def).collect();
    let mut seen = HashSet::new();
    while let Some(trait_def) = queue.pop() {
        if !seen.insert(trait_def) {
            continue;
        }
        if let Some(item) = child_named(db, trait_def, name, DefKind::Const)
            && is_assoc_type(db, item)
        {
            return Some(item);
        }
        queue.extend(db.trait_def(trait_def).supers.iter().map(|s| s.def));
    }
    None
}

/// Whether the constant `def` is an associated type: declared with type
/// `type` or `type(...)`.
pub fn is_assoc_type(db: &mut Db, def: DefId) -> bool {
    let data = db.def(def).clone();
    let parsed = db.file_ast(data.file);
    let ItemKind::Const(decl) = &parsed.ast[data.item.expect("constants are items")].kind else {
        return false;
    };
    decl.ty
        .is_some_and(|ty| matches!(parsed.ast[ty].kind, ExprKind::TypeType { .. }))
}

/// The type an impl's associated-type constant stands for.
pub fn assoc_value(db: &mut Db, def: DefId) -> TyId {
    db.assoc_ty(def).ty.unwrap_or(TyId::ERROR)
}

/// The value of the variant `name` of the enum `def`.
pub fn variant_value(db: &mut Db, def: DefId, name: Symbol) -> Option<i64> {
    match &db.adt(def).kind {
        AdtKind::Enum { variants, .. } => variants.iter().find(|(n, _)| *n == name).map(|(_, v)| *v),
        _ => None,
    }
}

// -------------------------------------------------------------------------
// Impl heads

/// The coherence rule from the syntax doc: an impl's type must be a type
/// constructor applied to distinct parameters of the impl, using every one,
/// so finding the impl for a type is a single lookup on its constructor.
pub fn head_is_simple(db: &mut Db, impl_def: DefId, self_ty: TyId, param_count: usize) -> bool {
    // Each impl parameter may appear once; `claim` records it.
    let mut seen: Vec<u32> = Vec::new();
    let mut claim = |param: Option<GenericId>| match param {
        Some(p) if p.owner == impl_def && !seen.contains(&p.index) => {
            seen.push(p.index);
            true
        }
        _ => false,
    };
    let as_param = |db: &Db, ty: TyId| match db.types.kind(ty) {
        TyKind::Param(p) => Some(*p),
        _ => None,
    };
    let simple = match db.types.kind(self_ty).clone() {
        TyKind::Error => return true,
        TyKind::Prim(_) => true,
        TyKind::Ref { to, .. } | TyKind::Raw(to) | TyKind::Optional(to) | TyKind::Slice(to) => claim(as_param(db, to)),
        TyKind::Named { args, .. } => args.iter().all(|arg| match arg {
            Arg::Ty(ty) => claim(as_param(db, *ty)),
            Arg::Value(value) => claim(value.as_param()),
        }),
        _ => false,
    };
    simple && (seen.len() == param_count)
}
