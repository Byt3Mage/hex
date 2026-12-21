//! The signatures of items: generic parameters, function signatures, the
//! fields of structs and unions, enum variants, traits and impl headers.
//! Each is one query on `Db`, computed once per definition from its AST.
//!
//! These queries only describe items. Whether an impl's methods match its
//! trait, and whether impls overlap, are checked with the traits.

use std::rc::Rc;

use crate::fx::HashMap;

use super::{
    alias::Alias,
    errors::SemaErrorKind,
    lower_ty::Lower,
    poly::Poly,
    subst::Subst,
    tables::attributes::Attrs,
    traits,
    ty::{Arg, Field, GenericId, List, Prim, TraitRef, TraitRefId, TyId, TyKind},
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
    /// The `where` predicates: `bool` expressions computed at compile time
    /// for each set of arguments, which must all be `true` (see
    /// `predicates`). They never add bounds to the parameters.
    pub preds: Box<[ExprId]>,
    /// What the item's `where` states as facts (spec 7.4), which hold
    /// inside the item and the items in it.
    pub facts: Vec<Fact>,
    pub diagnostics: Vec<Diagnostic>,
}

/// One generic parameter. Type parameters and value parameters are one
/// thing: a comptime parameter with a type. A type parameter's type is
/// `type`, or `type(Ord)` with its bounds; a bare `T` is `T: type`. A value
/// parameter such as `N: int` has the value's type.
#[derive(Debug)]
pub struct GenericParam {
    pub name: Symbol,
    pub ty: TyId,
    /// For a comptime parameter of a function, written among its `(...)`
    /// parameters, its position there: the call gives its value at that
    /// position. `None` for a parameter in `<...>`, which is inferred, and
    /// for the parameters of types and traits.
    pub position: Option<u32>,
}

/// A fact a `where` states (spec 7.4), about an associated type of a
/// parameter or of `Self`, as `I::Item`, written `assoc` here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fact {
    /// `I::Item: type(Ord)`: it implements these traits.
    Bound { assoc: TyId, bounds: List<TraitRefId> },
    /// `J::Item == I::Item`, written as `pred`: it is `to`.
    Equal { assoc: TyId, to: TyId, pred: ExprId },
}

impl GenericParam {
    /// The trait bounds of a type parameter; `None` for a value parameter.
    pub fn bounds(&self, db: &Db) -> Option<List<TraitRefId>> {
        match db.types.kind(self.ty) {
            TyKind::Type(bounds) => Some(bounds),
            _ => None,
        }
    }

    /// Whether the parameter's values are types.
    pub fn is_type(&self, db: &Db) -> bool {
        matches!(db.types.kind(self.ty), TyKind::Type(_))
    }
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

#[derive(Clone, Debug)]
pub enum AdtKind {
    Struct(Vec<(Field, TyId)>),
    Union(Vec<(Field, TyId)>),
    Enum {
        backing: TyId,
        variants: Vec<(Symbol, i128)>,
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
    let (params, preds): (Vec<(Ident, Option<ExprId>, Option<u32>)>, &[ExprId]) = match &parsed.ast[item].kind {
        ItemKind::Fn(decl) => {
            let inferred = parsed.ast.list(decl.generics).iter().map(|g| (g.name, g.kind, None));
            let comptime = decl
                .comptime_generics(&parsed.ast)
                .map(|(position, param, name)| (name, param.ty, Some(position as u32)));
            (inferred.chain(comptime).collect(), parsed.ast.list(decl.preds))
        }
        ItemKind::Impl(decl) => (
            parsed
                .ast
                .list(decl.generics)
                .iter()
                .map(|g| (g.name, g.kind, None))
                .collect(),
            parsed.ast.list(decl.preds),
        ),
        ItemKind::Struct(decl) | ItemKind::Union(decl) => (
            parsed
                .ast
                .list(decl.params)
                .iter()
                .map(|p| (p.name, Some(p.ty), None))
                .collect(),
            parsed.ast.list(decl.preds),
        ),
        ItemKind::Trait(decl) => (
            parsed
                .ast
                .list(decl.params)
                .iter()
                .map(|p| (p.name, Some(p.ty), None))
                .collect(),
            parsed.ast.list(decl.preds),
        ),
        // A parameterized constant: its parameters are written like a type
        // constructor's, and it has no `where`.
        ItemKind::Const(decl) => (
            parsed
                .ast
                .list(decl.params)
                .iter()
                .map(|p| (p.name, Some(p.ty), None))
                .collect(),
            &[],
        ),
        _ => return Rc::default(),
    };
    let mut out: Vec<GenericParam> = Vec::with_capacity(params.len());
    lower.earlier = Some(Vec::with_capacity(params.len()));
    for (name, kind, position) in params {
        // One namespace holds every parameter of the list (spec 4.0.1).
        if out.iter().any(|earlier| earlier.name == name.name) {
            let text = lower.db.name(name.name).to_string();
            let _ = lower.error(name.span, SemaErrorKind::Duplicate { name: text });
        }
        let ty = param_ty(&mut lower, kind, position.is_some());
        let param = GenericParam { name: name.name, ty, position };
        let bounds = param.bounds(lower.db).unwrap_or_default();
        if let Some(earlier) = &mut lower.earlier {
            earlier.push(bounds);
        }
        out.push(param);
    }
    let facts = where_facts(&mut lower, preds);
    Rc::new(Generics {
        params: out,
        preds: preds.into(),
        facts,
        diagnostics: lower.diagnostics,
    })
}

/// The facts an item's `where` states (spec 7.4). An `A == B` between two
/// types is a fact when one side is an associated type of a parameter or
/// of `Self`; any other predicate is only a check.
fn where_facts(lower: &mut Lower, preds: &[ExprId]) -> Vec<Fact> {
    let parsed = lower.ast();
    let mut facts = Vec::new();
    for &pred in preds {
        match parsed.ast[pred].kind {
            ExprKind::Is { lhs, rhs, fact: true } => {
                let assoc = lower.ty(lhs);
                let kind = lower.ty(rhs);
                if !is_param_assoc(&lower.db.types, assoc) {
                    if !lower.db.types.is_error(assoc) {
                        let _ = lower.error(parsed.ast[lhs].span, SemaErrorKind::FactNotAssoc);
                    }
                    continue;
                }
                match lower.db.types.kind(kind) {
                    TyKind::Type(bounds) => facts.push(Fact::Bound { assoc, bounds }),
                    TyKind::Error(_) => {}
                    _ => {
                        let what = lower.text(rhs);
                        let _ = lower.error(parsed.ast[rhs].span, SemaErrorKind::NotAConstraint { what });
                    }
                }
            }
            ExprKind::Binary { op: BinOp::Eq, lhs, rhs } => {
                // Only an equation naming an associated type of a parameter
                // is a fact, and its sides are types then; any other, as
                // `N == 3`, is a predicate between values, checked as one.
                if !lower.names_param_assoc(lhs) && !lower.names_param_assoc(rhs) {
                    continue;
                }
                let (a, b) = (lower.ty(lhs), lower.ty(rhs));
                if lower.db.types.is_error(a) || lower.db.types.is_error(b) {
                    continue;
                }
                if is_param_assoc(&lower.db.types, a) {
                    facts.push(Fact::Equal { assoc: a, to: b, pred });
                } else if is_param_assoc(&lower.db.types, b) {
                    facts.push(Fact::Equal { assoc: b, to: a, pred });
                }
            }
            _ => {}
        }
    }
    facts
}

/// Whether `ty` is an associated type of a generic parameter, at any depth,
/// as `I::Item` or `I::IntoIter::Item`.
fn is_param_assoc(types: &crate::sema::ty::Types, ty: TyId) -> bool {
    crate::stack::deep(|| match types.kind(ty) {
        TyKind::Assoc { of, .. } => matches!(types.kind(of), TyKind::Param(_)) || is_param_assoc(types, of),
        _ => false,
    })
}

/// The facts that hold where the compiler is now (spec 7.4): those of the
/// item whose signature or body the innermost query checks, and of the
/// impl or trait it is in. Any other innermost query, as another item's
/// signature, sees none.
pub fn facts_here(db: &mut Db) -> Vec<Fact> {
    let Some(owner) = db.fact_scope() else { return Vec::new() };
    let mut facts = db.generics(owner).facts.clone();
    if let Some(parent) = generic_parent(db, owner) {
        facts.extend(db.generics(parent).facts.iter().copied());
    }
    facts
}

/// The type an `A == B` fact that holds here makes the associated type
/// `item` of `of`, if one does.
pub fn fact(db: &mut Db, of: TyId, args: List<Arg>, item: DefId) -> Option<TyId> {
    let facts = facts_here(db);
    if facts.is_empty() {
        return None;
    }
    let assoc = db.types.intern(TyKind::Assoc { of, args, item });
    facts.iter().find_map(|fact| match *fact {
        Fact::Equal { assoc: written, to, .. } if written == assoc => Some(to),
        _ => None,
    })
}

pub fn fn_sig(db: &mut Db, def: DefId) -> Rc<FnSig> {
    let found = db.item_kind(
        def,
        |kind| match kind {
            ItemKind::Fn(decl) => Some(decl),
            _ => None,
        },
        "a signature is asked for of something that is not a function",
    );
    let (parsed, decl) = match found {
        Ok(found) => found,
        Err(reported) => {
            let ret = db.types.error(reported);
            return Rc::new(FnSig {
                params: Vec::new(),
                ret,
                attrs: db.def(def).attrs,
                diagnostics: Vec::new(),
            });
        }
    };
    let decl = &decl;
    let mut lower = Lower::new(db, def);
    // Comptime parameters are generic parameters (see `generics`); only
    // the others are passed at run time.
    let mut params = Vec::with_capacity(decl.params.len());
    for param in decl.runtime_params(&parsed.ast) {
        let ty = match param.ty {
            Some(ty) => lower.value_ty(ty),
            // The parser reports a parameter without a type.
            None => {
                let reported = lower.parse_error_at(param.span);
                lower.db.types.error(reported)
            }
        };
        params.push(ty);
    }
    let ret = match decl.ret {
        Some(ret) => lower.value_ty(ret),
        None => lower.db.types.prim(Prim::Void),
    };
    let attrs = lower.db.def(def).attrs;
    let in_trait = lower
        .db
        .def(def)
        .parent
        .is_some_and(|p| lower.db.def(p).kind == DefKind::Trait);
    let span = decl.name.span;
    match (decl.body.is_some(), attrs.body_supplied) {
        (true, true) => {
            let _ = lower.error(span, SemaErrorKind::UnexpectedBody);
        }
        (false, false) if !in_trait => {
            let _ = lower.error(span, SemaErrorKind::MissingBody);
        }
        _ => {}
    }
    // A `#[native]` or `#[syscall]` function is linked by its path, so the
    // library that supplies it declares it in its own package, or `core`
    // the runtime's, as a free function with one signature: no generic or
    // comptime parameters.
    if attrs.foreign.is_some() {
        let package = lower.db.def(def).package;
        if (package != lower.db.core_package()) && !lower.db.is_library(package) {
            let _ = lower.error(span, SemaErrorKind::ForeignOutsideLibrary);
        }
        let free = lower
            .db
            .def(def)
            .parent
            .is_some_and(|p| lower.db.def(p).kind == DefKind::Module);
        let generic = !parsed.ast.list(decl.generics).is_empty()
            || (decl.runtime_params(&parsed.ast).count() != parsed.ast.list(decl.params).len());
        if !free || generic {
            let _ = lower.error(span, SemaErrorKind::ForeignNotFree);
        }
    }
    Rc::new(FnSig { params, ret, attrs, diagnostics: lower.diagnostics })
}

pub fn adt(db: &mut Db, def: DefId) -> Rc<Adt> {
    /// The declaration of a struct, union or enum.
    enum AdtDecl {
        Struct(TypeDecl),
        Union(TypeDecl),
        Enum(EnumDecl),
    }
    let found = db.item_kind(
        def,
        |kind| match kind {
            ItemKind::Struct(decl) => Some(AdtDecl::Struct(decl)),
            ItemKind::Union(decl) => Some(AdtDecl::Union(decl)),
            ItemKind::Enum(decl) => Some(AdtDecl::Enum(decl)),
            _ => None,
        },
        "fields are asked for of something that is not a struct, union or enum",
    );
    // An internal error, which stops the compile; the type has no fields.
    let Ok((parsed, decl)) = found else {
        let attrs = db.def(def).attrs;
        return Rc::new(Adt {
            kind: AdtKind::Struct(Vec::new()),
            attrs,
            diagnostics: Vec::new(),
        });
    };
    let mut lower = Lower::new(db, def);
    let kind = match decl {
        AdtDecl::Struct(decl) => AdtKind::Struct(lower.fields(parsed.ast.list(decl.fields))),
        AdtDecl::Union(decl) => AdtKind::Union(lower.fields(parsed.ast.list(decl.fields))),
        AdtDecl::Enum(decl) => {
            let (backing, variants) = lower.enum_parts(decl.backing, parsed.ast.list(decl.variants));
            AdtKind::Enum { backing, variants }
        }
    };
    let attrs = lower.db.def(def).attrs;
    Rc::new(Adt { kind, attrs, diagnostics: lower.diagnostics })
}

/// The rules on the declaration of the resource `def` (spec 12.3): it takes
/// no parameters and has no fields, since its state is its library's
/// payload, which only the library's Rust code sees.
pub fn resource_diagnostics(db: &mut Db, def: DefId) -> Vec<Diagnostic> {
    let data = db.def(def).clone();
    let name = crate::sema::display::def_name(db, def);
    let error = |kind| Diagnostic::sema(data.decl_file, data.name_span, kind);
    if !db.generics(def).params.is_empty() {
        return vec![error(SemaErrorKind::ResourceGeneric { name })];
    }
    let has_fields = match &db.adt(def).kind {
        AdtKind::Struct(fields) | AdtKind::Union(fields) => !fields.is_empty(),
        AdtKind::Enum { .. } => false,
    };
    if has_fields {
        return vec![error(SemaErrorKind::ResourceFields { name })];
    }
    Vec::new()
}

/// Whether `ty` is a resource type: a struct of a library's package written
/// `#[resource]` (see `tables::attributes`).
pub fn is_resource(db: &mut Db, ty: TyId) -> bool {
    let TyKind::Named { def, .. } = db.types.kind(ty) else { return false };
    db.def(def).attrs.resource
}

pub fn trait_def(db: &mut Db, def: DefId) -> Rc<TraitDef> {
    let found = db.item_kind(
        def,
        |kind| match kind {
            ItemKind::Trait(decl) => Some(decl),
            _ => None,
        },
        "a trait is asked for of something that is not one",
    );
    // An internal error, which stops the compile; the trait is empty.
    let Ok((parsed, decl)) = found else { return Rc::default() };
    let decl = &decl;
    let mut lower = Lower::new(db, def);
    let supers = match decl.supers {
        Some(expr) => match &parsed.ast[expr].kind {
            ExprKind::TypeType { bounds } => lower.bounds(parsed.ast.list_or_empty(*bounds)),
            _ => lower.trait_ref(expr).into_iter().collect(),
        },
        None => Vec::new(),
    };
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
    let found = db.item_kind(
        def,
        |kind| match kind {
            ItemKind::Impl(decl) => Some(decl),
            _ => None,
        },
        "an impl's header is asked for of something that is not one",
    );
    let (parsed, decl) = match found {
        Ok(found) => found,
        Err(reported) => {
            let self_ty = db.types.error(reported);
            return Rc::new(ImplHeader {
                inherent: false,
                trait_ref: None,
                self_ty,
                diagnostics: Vec::new(),
            });
        }
    };
    let mut lower = Lower::new(db, def);
    lower.in_impl_header = true;
    let trait_ref = decl.trait_ref.and_then(|t| lower.trait_ref(t).ok());
    let self_ty = lower.ty(decl.self_ty);
    let trait_args = trait_ref.map(|t| t.args);
    match check_head(lower.db, def, self_ty, trait_args) {
        Ok(()) => {}
        Err(HeadProblem::NotSimple) => {
            let span = parsed.ast[decl.self_ty].span;
            let _ = lower.error(span, SemaErrorKind::ImplHeadNotSimple);
        }
        Err(HeadProblem::Unplaced(index)) => {
            let param = parsed.ast.list(decl.generics)[index];
            let name = lower.db.name(param.name.name).to_string();
            let _ = lower.error(param.span, SemaErrorKind::ImplParamUnplaced { name });
        }
    }
    Rc::new(ImplHeader {
        inherent: decl.trait_ref.is_none(),
        trait_ref,
        self_ty,
        diagnostics: lower.diagnostics,
    })
}

pub fn assoc_ty(db: &mut Db, def: DefId) -> Rc<AssocTy> {
    let found = db.item_kind(
        def,
        |kind| match kind {
            ItemKind::Const(decl) => Some(decl),
            _ => None,
        },
        "an associated type is asked for of something that is not a constant",
    );
    let (_, decl) = match found {
        Ok(found) => found,
        Err(reported) => {
            return Rc::new(AssocTy {
                ty: Some(db.types.error(reported)),
                diagnostics: Vec::new(),
            });
        }
    };
    let mut lower = Lower::new(db, def);
    let in_impl = lower
        .db
        .def(def)
        .parent
        .is_some_and(|parent| lower.db.def(parent).kind == DefKind::Impl);
    let ty = match decl.value {
        Some(value) => Some(lower.ty(value)),
        // Only a trait may leave its associated type to the impls.
        None if in_impl => {
            let span = lower.db.def(def).name_span;
            let reported = lower.error(span, SemaErrorKind::ConstWithoutValue);
            Some(lower.db.types.error(reported))
        }
        None => None,
    };
    Rc::new(AssocTy { ty, diagnostics: lower.diagnostics })
}

// -------------------------------------------------------------------------
// Generic parameters

/// The type of one generic parameter from what follows its `:`. Nothing
/// means `type`. `type` and `type(...)` make a type parameter; anything else
/// is the type of a value parameter. A value parameter of a type or trait,
/// or in `<...>`, must be an integer, `bool`, `char` or a plain enum,
/// because values in types must compare exactly. A comptime parameter of a
/// function, in `(...)`, may have any type: a value that is not a number
/// is computed whole and compared by what it holds.
fn param_ty(lower: &mut Lower, kind: Option<ExprId>, comptime_fn_param: bool) -> TyId {
    let Some(kind) = kind else {
        return lower.db.types.intern(TyKind::Type(List::EMPTY));
    };
    let parsed = lower.ast();
    let ty = lower.ty(kind);
    if matches!(lower.db.types.kind(ty), TyKind::Type(_)) || comptime_fn_param {
        return ty;
    }
    let allowed = match lower.db.types.kind(ty) {
        TyKind::Prim(prim) => prim.is_int() || matches!(prim, Prim::Bool | Prim::Char),
        TyKind::Named { def, .. } => lower.db.def(def).kind == DefKind::Enum,
        TyKind::Error(_) => true,
        _ => false,
    };
    if !allowed {
        let _ = lower.error(parsed.ast[kind].span, SemaErrorKind::BadValueParam);
    }
    ty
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
        ItemKind::Fn(decl) => match parsed.ast.list(decl.generics).get(param.index as usize) {
            Some(generic) => generic.kind,
            None => {
                let comptime = (param.index as usize) - decl.generics.len();
                decl.comptime_generics(&parsed.ast)
                    .nth(comptime)
                    .and_then(|(_, p, _)| p.ty)
            }
        },
        ItemKind::Impl(decl) => parsed
            .ast
            .list(decl.generics)
            .get(param.index as usize)
            .and_then(|g| g.kind),
        ItemKind::Struct(decl) | ItemKind::Union(decl) => {
            parsed.ast.list(decl.params).get(param.index as usize).map(|p| p.ty)
        }
        ItemKind::Trait(decl) => parsed.ast.list(decl.params).get(param.index as usize).map(|p| p.ty),
        ItemKind::Const(decl) => parsed.ast.list(decl.params).get(param.index as usize).map(|p| p.ty),
        _ => None,
    };
    let Some(kind) = kind else { return true };
    match &parsed.ast[kind].kind {
        ExprKind::TypeType { .. } => true,
        // A constant naming a constraint, as `T: Num` with
        // `const Num = type(Add, Eq);`, makes a type parameter too.
        ExprKind::Name(_) | ExprKind::Path { .. } => {
            let res = db.resolve_def(param.owner);
            match res.names.get(&kind) {
                Some(&Res::Def(def)) if db.def(def).kind == DefKind::Const => {
                    let ty = Lower::new(db, param.owner).ty(kind);
                    matches!(db.types.kind(ty), TyKind::Type(_))
                }
                _ => false,
            }
        }
        // So does a transparent constant with parameters whose value is a
        // constraint, as `T: Summable(T)` with `const Summable(R: type):
        // type = type(Copy, Add(R));` (spec 7.6.8). Its value is read in
        // terms of its own parameters, so the arguments, which may name
        // this very parameter, are not lowered here.
        ExprKind::Call { callee, inferred: None, .. }
            if matches!(parsed.ast[*callee].kind, ExprKind::Name(_) | ExprKind::Path { .. }) =>
        {
            let res = db.resolve_def(param.owner);
            match res.names.get(callee) {
                Some(&Res::Def(def)) if db.def(def).kind == DefKind::Const => {
                    matches!(db.alias(def), Some(Alias::Transparent(value)) if matches!(db.types.kind(value), TyKind::Type(_)))
                }
                _ => false,
            }
        }
        _ => false,
    }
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
            match generics.params[index].is_type(db) {
                true => Arg::Ty(db.types.intern(TyKind::Param(param))),
                false => Arg::Value(db.types.intern_poly(Poly::param(param))),
            }
        })
        .collect()
}

/// Whether a value of `ty` can be a value inside a type: an integer,
/// `bool`, `char` or plain enum, held as a number.
pub fn is_scalar(db: &Db, ty: TyId) -> bool {
    match db.types.kind(ty) {
        TyKind::Prim(prim) => prim.is_int() || matches!(prim, Prim::Bool | Prim::Char),
        TyKind::Named { def, .. } => db.def(def).kind == DefKind::Enum,
        TyKind::Enum { .. } | TyKind::Error(_) => true,
        _ => false,
    }
}

/// The positions of `def`'s comptime parameters among its `(...)`
/// parameters, each with its generic parameter's index.
pub fn comptime_positions(db: &mut Db, def: DefId) -> Vec<(usize, usize)> {
    let generics = db.generics(def);
    generics
        .params
        .iter()
        .enumerate()
        .filter_map(|(index, param)| param.position.map(|position| (position as usize, index)))
        .collect()
}

/// The arguments of a call of `def` that are passed at run time: every
/// argument not at the position of a comptime parameter. Argument `i` is
/// for parameter `i + first`: a method call's arguments start after its
/// receiver, at 1.
pub fn runtime_args<A: Copy>(db: &mut Db, def: DefId, args: &[A], first: usize) -> Vec<A> {
    let comptime = comptime_positions(db, def);
    args.iter()
        .enumerate()
        .filter(|(index, _)| !comptime.iter().any(|&(p, _)| p == (index + first)))
        .map(|(_, &arg)| arg)
        .collect()
}

/// The visibility field `index` of the struct or union `def` is declared
/// with.
pub fn field_vis(db: &mut Db, def: DefId, index: usize) -> Visibility {
    let found = db.item_kind(
        def,
        |kind| match kind {
            ItemKind::Struct(decl) | ItemKind::Union(decl) => Some(decl),
            _ => None,
        },
        "a field's visibility is asked for of something that is not a struct or union",
    );
    match found {
        Ok((parsed, decl)) => match parsed.ast.list(decl.fields).get(index) {
            Some(field) => field.vis,
            None => {
                let at = Some((db.def(def).file, db.def(def).name_span));
                let _ = db.internal_error(Diagnostic::internal(at, "a field past a struct's last is named"));
                Visibility::Private
            }
        },
        // An internal error, which stops the compile.
        Err(_) => Visibility::Private,
    }
}

/// Whether field `index` of the struct or union `def` can be named from
/// module `from`.
pub fn field_visible(db: &mut Db, def: DefId, index: usize, from: DefId) -> bool {
    let vis = field_vis(db, def, index);
    let module = db.def(def).module;
    crate::resolve::visible(db, vis, module, from)
}

/// The generic parameters an instance of an item declared in `owner`
/// gives arguments to, in instance order: those of the impl or trait
/// `owner` is declared in, the trait's `Self`, then `owner`'s own.
pub fn instance_params(db: &mut Db, owner: DefId) -> Vec<GenericId> {
    let mut params = Vec::new();
    if let Some(parent) = generic_parent(db, owner) {
        let count = db.generics(parent).params.len();
        params.extend((0..count).map(|index| GenericId { owner: parent, index: index as u32 }));
        if db.def(parent).kind == DefKind::Trait {
            params.push(GenericId { owner: parent, index: GenericId::SELF });
        }
    }
    let count = db.generics(owner).params.len();
    params.extend((0..count).map(|index| GenericId { owner, index: index as u32 }));
    // A trait's own `where` is computed for an implementing type too, which
    // its `Self` follows its parameters as.
    if db.def(owner).kind == DefKind::Trait {
        params.push(GenericId { owner, index: GenericId::SELF });
    }
    params
}

/// The impl or trait whose generic parameters `def` can use, if `def` is
/// declared directly inside one.
pub fn generic_parent(db: &Db, def: DefId) -> Option<DefId> {
    db.def(def)
        .parent
        .filter(|&parent| matches!(db.def(parent).kind, DefKind::Impl | DefKind::Trait))
}

/// Every generic parameter `def` can use, as arguments that stand for
/// themselves: the enclosing impl's or trait's, then the trait's `Self`,
/// then `def`'s own. This is the order an instance lists its arguments in
/// (see `mir::instance`).
pub fn identity_args(db: &mut Db, def: DefId) -> Vec<Arg> {
    let mut args = Vec::new();
    if let Some(parent) = generic_parent(db, def) {
        args.extend(own_args(db, parent));
        if db.def(parent).kind == DefKind::Trait {
            let param = GenericId { owner: parent, index: GenericId::SELF };
            args.push(Arg::Ty(db.types.intern(TyKind::Param(param))));
        }
    }
    args.extend(own_args(db, def));
    if db.def(def).kind == DefKind::Trait {
        let param = GenericId { owner: def, index: GenericId::SELF };
        args.push(Arg::Ty(db.types.intern(TyKind::Param(param))));
    }
    args
}

/// The traits that bound the type a type function or computed constant
/// `def` gives for `args`, before it is run: the bounds of its declared
/// type, `type(...)`, with `args` put in.
pub fn call_bounds(db: &mut Db, def: DefId, args: List<Arg>) -> List<TraitRefId> {
    let declared = match db.def(def).kind {
        DefKind::Fn => Some(db.fn_sig(def).ret),
        _ => db.const_type(def),
    };
    let Some(declared) = declared else { return List::EMPTY };
    let TyKind::Type(bounds) = db.types.kind(declared) else { return List::EMPTY };
    let subst = Subst::of_params(&db.types, def, args);
    let mut out = Vec::with_capacity(bounds.len());
    for i in 0..bounds.len() {
        let bound = db.types.trait_ref(db.types.at(bounds, i));
        let bound = subst.trait_ref(db, bound);
        out.push(db.types.intern_trait_ref(bound));
    }
    db.types.intern_list(&out)
}

/// The traits that bound the associated type `item` of a trait, read
/// through `of` with the trait's arguments `args` while no impl is known:
/// the bounds of its declared type, `const Hasher: type(Hasher)`, with
/// `Self` and the trait's parameters put in.
pub fn assoc_bounds(db: &mut Db, item: DefId, of: TyId, args: List<Arg>) -> List<TraitRefId> {
    let Some(declared) = db.const_type(item) else { return List::EMPTY };
    let TyKind::Type(bounds) = db.types.kind(declared) else { return List::EMPTY };
    let Some(trait_def) = db.def(item).parent else { return List::EMPTY };
    let mut subst = Subst::of_params(&db.types, trait_def, args);
    subst.insert(GenericId { owner: trait_def, index: GenericId::SELF }, Arg::Ty(of));
    let mut out = Vec::with_capacity(bounds.len());
    for i in 0..bounds.len() {
        let bound = db.types.trait_ref(db.types.at(bounds, i));
        let bound = subst.trait_ref(db, bound);
        out.push(db.types.intern_trait_ref(bound));
    }
    // A `P: K` fact that holds here adds K's traits.
    let facts = facts_here(db);
    if !facts.is_empty() {
        let assoc = db.types.intern(TyKind::Assoc { of, args, item });
        for fact in facts {
            if let Fact::Bound { assoc: written, bounds } = fact
                && written == assoc
            {
                out.extend(db.types.list(bounds).iter().copied());
            }
        }
    }
    db.types.intern_list(&out)
}

/// The traits that bound a type parameter. A trait's `Self` is bounded by
/// the trait itself.
pub fn param_bounds(db: &mut Db, param: GenericId) -> List<TraitRefId> {
    if param.index == GenericId::SELF {
        let args = own_args(db, param.owner);
        let args = db.types.intern_list(&args);
        let bound = db
            .types
            .intern_trait_ref(TraitRef { def: param.owner, args, assoc: List::EMPTY });
        return db.types.intern_list(&[bound]);
    }
    let generics = db.generics(param.owner);
    generics
        .params
        .get(param.index as usize)
        .and_then(|p| p.bounds(db))
        .unwrap_or_default()
}

// -------------------------------------------------------------------------
// Members

/// The definitions declared directly inside `parent`, such as a trait's
/// methods or an impl's constants, in source order.
pub fn children(db: &mut Db, parent: DefId) -> Rc<[DefId]> {
    let package = db.def(parent).package;
    let items = db.package_items(package);
    items.children.get(&parent).cloned().unwrap_or_else(|| Rc::new([]))
}

/// The member of `parent` with this name and kind: the first declared,
/// when a mistaken program declares two.
pub fn child_named(db: &mut Db, parent: DefId, name: Symbol, kind: DefKind) -> Option<DefId> {
    let package = db.def(parent).package;
    db.package_items(package).members.get(&(parent, name, kind)).copied()
}

/// The associated type named `name` in any of `bounds` or their
/// supertraits, for the type `self_ty` they bound: the trait's
/// `const name: type`, and the arguments of the bound that declares it.
/// The first bound that declares the name wins.
pub fn find_assoc(db: &mut Db, bounds: List<TraitRefId>, self_ty: TyId, name: Symbol) -> Option<(DefId, List<Arg>)> {
    for bound in traits::elaborate(db, bounds, self_ty) {
        if let Some(item) = child_named(db, bound.def, name, DefKind::Const)
            && is_assoc_type(db, item)
        {
            return Some((item, bound.args));
        }
    }
    None
}

/// Whether the constant `def` is an associated type: declared in an impl
/// or trait with type `type` or `type(...)`.
pub fn is_assoc_type(db: &mut Db, def: DefId) -> bool {
    // A constant of type `type` outside any impl or trait is an ordinary
    // constant whose value is a type, computed at compile time.
    if generic_parent(db, def).is_none() {
        return false;
    }
    let data = db.def(def).clone();
    let parsed = db.file_ast(data.file);
    let Some(ItemKind::Const(decl)) = data.item.map(|item| parsed.ast[item].kind) else {
        return false;
    };
    decl.ty
        .is_some_and(|ty| matches!(parsed.ast[ty].kind, ExprKind::TypeType { .. }))
}

/// The type an impl's associated-type constant stands for. An impl's has
/// one always (`assoc_ty`), so one without is an internal error.
pub fn assoc_value(db: &mut Db, def: DefId) -> TyId {
    if let Some(ty) = db.assoc_ty(def).ty {
        return ty;
    }
    let at = Some((db.def(def).file, db.def(def).name_span));
    let reported = db.internal_error(Diagnostic::internal(at, "an impl's associated type has no value"));
    db.types.error(reported)
}

/// The value of the variant `name` of the enum `def`.
/// The declared type of the value parameter `param`, or `None` while
/// its owner's parameters are being worked out.
pub fn param_type(db: &mut Db, param: GenericId) -> Option<TyId> {
    db.generics(param.owner).params.get(param.index as usize).map(|p| p.ty)
}

pub fn variant_value(db: &mut Db, def: DefId, name: Symbol) -> Option<i128> {
    match &db.adt(def).kind {
        AdtKind::Enum { variants, .. } => variants.iter().find(|(n, _)| *n == name).map(|(_, v)| *v),
        _ => None,
    }
}

// -------------------------------------------------------------------------
// Impl heads

/// What is wrong with an impl's head (spec 6.2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeadProblem {
    /// The type is not a type constructor applied to distinct parameters
    /// of the impl.
    NotSimple,
    /// The impl parameter at this index is neither in the type nor a whole
    /// argument of the trait, so no use of the impl can give it a value.
    Unplaced(usize),
}

/// Checks the head of `impl_def`: its type `self_ty` must be a type
/// constructor applied to distinct parameters of the impl, as `List(T)`,
/// `[T; N]`, and `struct { x: A, y: B }` are, or a type with no parts, as
/// a primitive or an anonymous enum is; and each parameter must be one of
/// those or a whole argument of the trait, among `trait_args`, as `T` is
/// in `impl<T> Mul(T) for V`.
pub fn check_head(
    db: &mut Db,
    impl_def: DefId,
    self_ty: TyId,
    trait_args: Option<List<Arg>>,
) -> Result<(), HeadProblem> {
    // Each impl parameter may appear in the type once; `claim` records it.
    let mut seen: Vec<u32> = Vec::new();
    let mut claim = |param: Option<GenericId>| match param {
        Some(p) if p.owner == impl_def && !seen.contains(&p.index) => {
            seen.push(p.index);
            true
        }
        _ => false,
    };
    let as_param = |db: &Db, ty: TyId| match db.types.kind(ty) {
        TyKind::Param(p) => Some(p),
        _ => None,
    };
    let simple = match db.types.kind(self_ty) {
        TyKind::Error(_) => return Ok(()),
        TyKind::Prim(_) => true,
        // Only the bare `any`, which covers every `any(..)` (see `Head::Any`).
        TyKind::Any(traits) => traits.is_empty(),
        TyKind::Ref { to, .. } | TyKind::Raw(to) | TyKind::Optional(to) | TyKind::Slice(to) => claim(as_param(db, to)),
        TyKind::Array(elem, len) => claim(as_param(db, elem)) && claim(db.types.poly(len).as_param()),
        TyKind::Named { args, .. } => db.types.list(args).iter().all(|&arg| match arg {
            Arg::Ty(ty) => claim(as_param(db, ty)),
            Arg::Value(value) => claim(db.types.poly(value).as_param()),
        }),
        // An anonymous struct's constructor is its field names; each
        // field's type is a part.
        TyKind::Record { fields, .. } => db.types.list(fields).iter().all(|&(_, ty)| claim(as_param(db, ty))),
        // An anonymous enum has no parts, so it is its own constructor,
        // unless its backing type is not known yet.
        TyKind::Enum { .. } => !db.types.mentions_params(self_ty),
        _ => false,
    };
    if !simple {
        return Err(HeadProblem::NotSimple);
    }
    for &arg in trait_args.map_or(&[][..], |args| db.types.list(args)) {
        let param = match arg {
            Arg::Ty(ty) => as_param(db, ty),
            Arg::Value(value) => db.types.poly(value).as_param(),
        };
        if let Some(param) = param
            && (param.owner == impl_def)
            && !seen.contains(&param.index)
        {
            seen.push(param.index);
        }
    }
    let count = db.generics(impl_def).params.len();
    match (0..count).find(|&index| !seen.contains(&(index as u32))) {
        Some(index) => Err(HeadProblem::Unplaced(index)),
        None => Ok(()),
    }
}

/// The path of `def` from its package's root, such as `time::sleep`: the
/// names of its enclosing modules, the root's being the package's, then its
/// own. A `#[native]` or `#[syscall]` function is linked by it.
pub fn path(db: &Db, def: DefId) -> String {
    let mut names = Vec::new();
    let mut at = Some(def);
    while let Some(current) = at {
        let data = db.def(current);
        // Only an impl has no name; a function in one is linked by the
        // impl's path without it.
        if let Some(name) = data.name {
            names.push(db.name(name));
        }
        at = data.parent;
    }
    names.reverse();
    names.join("::")
}

/// Whether `ty` is comptime-only (spec 5.6.3): `type` or a constraint
/// `type(..)`, or a struct, union, tuple, closure, array, slice, optional,
/// reference or raw pointer with a comptime-only part, or a function type
/// with a comptime-only parameter or result, whose functions run only at
/// compile time. A value of one exists only at compile time.
pub fn comptime_only(db: &mut Db, ty: TyId) -> bool {
    holds(db, ty, Holds::Type)
}

/// Whether the function `def` runs only at compile time (spec 5.6.5): a
/// parameter passed at run time, or its result, has a comptime-only type
/// as declared. Every call of one is computed at compile time, so it is
/// never compiled for run time: not a root, not an export.
pub fn runs_at_compile_time(db: &mut Db, def: DefId) -> bool {
    let sig = db.fn_sig(def);
    let parts: Vec<TyId> = sig.params.iter().copied().chain(std::iter::once(sig.ret)).collect();
    parts.into_iter().any(|ty| comptime_only(db, ty))
}

/// A property a type has when one of its parts has it, such as holding a
/// `type`. Each kind says which part has it on its own and which parts
/// it is looked for in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Holds {
    /// `type` or a constraint `type(..)`, which makes a type comptime-only
    /// (`comptime_only`). It is looked for in every part, a function
    /// type's parameters and result included.
    Type,
    /// A `&mut`, which a user attribute's value must not hold (spec
    /// 4.6.9). A function type or a closure's parameters and result hold
    /// none; what a closure captures is looked in.
    MutRef,
}

impl Holds {
    /// Whether the type of kind `kind` has the property on its own.
    fn base(self, kind: &TyKind) -> bool {
        match self {
            Holds::Type => matches!(kind, TyKind::Type(_) | TyKind::Prim(Prim::Module)),
            Holds::MutRef => matches!(kind, TyKind::Ref { mutable: true, .. }),
        }
    }

    /// The parts of a closure or function type to look in, besides a
    /// closure's captures.
    fn signature(self) -> bool {
        self == Holds::Type
    }
}

/// Whether `ty`, or one of its parts, has the property `what`. Each type
/// asked about is answered once.
///
/// A named type is answered from its declaration (`DeclHolds`), so a type
/// whose fields name ever larger instances of it, such as
/// `struct S(T: type) { next: ?&S(?T) }`, is answered without visiting
/// them.
pub fn holds(db: &mut Db, ty: TyId, what: Holds) -> bool {
    if let Some(&known) = db.holds.get(&(what, ty)) {
        return known;
    }
    let kind = db.types.kind(ty);
    let answer = what.base(&kind)
        || match kind {
            TyKind::Ref { to, .. }
            | TyKind::Raw(to)
            | TyKind::Optional(to)
            | TyKind::Slice(to)
            | TyKind::Array(to, _) => holds(db, to, what),
            TyKind::Named { def, args } => {
                let summary = holds_decl(db, def, what);
                let args = db.types.list(args).to_vec();
                summary.always
                    || args
                        .into_iter()
                        .zip(summary.through.iter())
                        .any(|(arg, &through)| match arg {
                            Arg::Ty(arg) => through && holds(db, arg, what),
                            Arg::Value(_) => false,
                        })
            }
            TyKind::Record { fields, .. } => {
                let fields: Vec<TyId> = db.types.list(fields).iter().map(|&(_, field)| field).collect();
                fields.into_iter().any(|field| holds(db, field, what))
            }
            TyKind::Closure { params, ret, captures, .. } => {
                let mut parts = db.types.list(captures).to_vec();
                if what.signature() {
                    parts.extend(db.types.list(params).iter().copied());
                    parts.push(ret);
                }
                parts.into_iter().any(|part| holds(db, part, what))
            }
            TyKind::Fn { params, ret } if what.signature() => {
                let mut parts = db.types.list(params).to_vec();
                parts.push(ret);
                parts.into_iter().any(|part| holds(db, part, what))
            }
            _ => false,
        };
    db.holds.insert((what, ty), answer);
    answer
}

/// What the declaration of a struct or union says about whether its
/// instances have a property (`Holds`): always, or when the argument for
/// one of the parameters marked in `through` has it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeclHolds {
    pub always: bool,
    pub through: Vec<bool>,
}

/// `DeclHolds` for the declaration `def` and the property `what`.
/// Declarations that name each other are answered together: each starts
/// as not having it, and every declaration reached is walked again until
/// no answer grows. An answer only ever grows and there are finitely
/// many, so this ends, and what it ends with holds for each of them, so
/// each is kept.
pub fn holds_decl(db: &mut Db, def: DefId, what: Holds) -> DeclHolds {
    if let Some(known) = db.holds_decls.get(&(what, def)) {
        return known.clone();
    }
    let mut found: HashMap<DefId, DeclHolds> = HashMap::default();
    loop {
        let mut walk = DeclWalk {
            what,
            found: &mut found,
            done: Vec::new(),
            grew: false,
        };
        walk.decl(db, def);
        if !walk.grew {
            break;
        }
    }
    let answer = found.get(&def).cloned().unwrap_or_default();
    db.holds_decls
        .extend(found.into_iter().map(|(def, held)| ((what, def), held)));
    answer
}

/// One pass of `holds_decl` over the declarations reached.
struct DeclWalk<'a> {
    what: Holds,
    /// The answers so far.
    found: &'a mut HashMap<DefId, DeclHolds>,
    /// The declarations this pass has started.
    done: Vec<DefId>,
    /// Whether an answer grew in this pass.
    grew: bool,
}

impl DeclWalk<'_> {
    /// The answer for `def` this pass, walking its fields the first time
    /// the pass reaches it. One the pass has started already gives what
    /// is known of it so far.
    fn decl(&mut self, db: &mut Db, def: DefId) -> DeclHolds {
        if self.done.contains(&def) {
            return self.found.get(&def).cloned().unwrap_or_default();
        }
        self.done.push(def);
        let fields: Vec<TyId> = match &db.adt(def).kind {
            AdtKind::Struct(fields) | AdtKind::Union(fields) => fields.iter().map(|&(_, field)| field).collect(),
            AdtKind::Enum { .. } => Vec::new(),
        };
        let count = db.generics(def).params.len();
        let mut answer = DeclHolds { always: false, through: vec![false; count] };
        for field in fields {
            self.part(db, def, field, &mut answer);
        }
        let before = self.found.get(&def).cloned().unwrap_or_default();
        let grown = DeclHolds {
            always: answer.always || before.always,
            through: (0..count)
                .map(|index| answer.through[index] || before.through.get(index).copied().unwrap_or(false))
                .collect(),
        };
        if grown != before {
            self.grew = true;
            self.found.insert(def, grown.clone());
        }
        grown
    }

    /// Adds to `answer` what the type `ty`, written in the declaration of
    /// `owner` in terms of its parameters, gives the property.
    fn part(&mut self, db: &mut Db, owner: DefId, ty: TyId, answer: &mut DeclHolds) {
        crate::stack::deep(|| {
            let kind = db.types.kind(ty);
            if self.what.base(&kind) {
                answer.always = true;
            }
            match kind {
                TyKind::Param(GenericId { owner: of, index }) => {
                    if of == owner
                        && let Some(through) = answer.through.get_mut(index as usize)
                    {
                        *through = true;
                    }
                }
                TyKind::Ref { to, .. }
                | TyKind::Raw(to)
                | TyKind::Optional(to)
                | TyKind::Slice(to)
                | TyKind::Array(to, _) => self.part(db, owner, to, answer),
                TyKind::Named { def, args } => {
                    let inner = self.decl(db, def);
                    answer.always |= inner.always;
                    let args = db.types.list(args).to_vec();
                    for (arg, through) in args.into_iter().zip(inner.through) {
                        if let (Arg::Ty(arg), true) = (arg, through) {
                            self.part(db, owner, arg, answer);
                        }
                    }
                }
                TyKind::Record { fields, .. } => {
                    let fields: Vec<TyId> = db.types.list(fields).iter().map(|&(_, field)| field).collect();
                    for field in fields {
                        self.part(db, owner, field, answer);
                    }
                }
                TyKind::Closure { params, ret, captures, .. } => {
                    let mut parts = db.types.list(captures).to_vec();
                    if self.what.signature() {
                        parts.extend(db.types.list(params).iter().copied());
                        parts.push(ret);
                    }
                    for part in parts {
                        self.part(db, owner, part, answer);
                    }
                }
                TyKind::Fn { params, ret } if self.what.signature() => {
                    let mut parts = db.types.list(params).to_vec();
                    parts.push(ret);
                    for part in parts {
                        self.part(db, owner, part, answer);
                    }
                }
                _ => {}
            }
        })
    }
}
