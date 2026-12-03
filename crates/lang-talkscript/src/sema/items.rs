use std::{collections::HashMap, rc::Rc};

use super::{
    AdtDef, AdtKind, AssocConst, ConstLevel, ConstVar, DeclaredType, FieldDef, FnSig, GenericArg, GenericParamDef,
    Generics, ImplCheck, ImplHeader, Intrinsic, Level, ParamKind, ParamSig, Pred, SemaErrorKind, Subst, TraitDef,
    TraitImpls, Ty, TyKind, VariantDef,
    lower::{Lowerer, ParamClass, const_param_ty},
    ty::Const,
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    resolve::{Builtin, DefId, DefKind, PatRes, Res},
    syntax::{ast::*, span::Span, symbol::Symbol},
};

fn item_of(db: &mut Db, def: DefId) -> Option<(Rc<crate::db::ParsedFile>, ItemId)> {
    let data = db.def(def).clone();
    let item = data.item?;
    Some((db.file_ast(data.file), item))
}

/// The members of an impl or trait, in declaration order.
fn members(db: &mut Db, owner: DefId) -> Vec<DefId> {
    let package = db.def(owner).package;
    let items = db.package_items(package);
    items
        .defs
        .iter()
        .copied()
        .filter(|&d| db.def(d).parent == Some(owner))
        .collect()
}

/// Reports attributes other than the ones `allowed` on this item.
fn check_attrs(lower: &mut Lowerer<'_>, item: &Item, allowed: &[&str], what: &'static str) {
    const KNOWN: &[&str] = &["linear", "host"];
    for attr in &item.attrs {
        let name = lower.db.name(attr.name.name).to_string();
        if !KNOWN.contains(&name.as_str()) {
            lower.error(attr.name.span, SemaErrorKind::UnknownAttribute { name });
        } else if !allowed.contains(&name.as_str()) {
            lower.error(attr.name.span, SemaErrorKind::MisplacedAttribute { name, item: what });
        }
    }
}

fn has_attr(db: &Db, item: &Item, name: &str) -> bool {
    item.attrs.iter().any(|attr| db.name(attr.name.name) == name)
}

/// The name and kind expression of each generic parameter as written.
fn param_decls(item: &Item) -> Vec<(Ident, Span, Option<ExprId>)> {
    match &item.kind {
        ItemKind::Fn(decl) => decl.generics.iter().map(|g| (g.name, g.span, g.kind)).collect(),
        ItemKind::Impl(decl) => decl.generics.iter().map(|g| (g.name, g.span, g.kind)).collect(),
        ItemKind::Struct(decl) | ItemKind::Union(decl) => {
            decl.params.iter().map(|p| (p.name, p.span, Some(p.ty))).collect()
        }
        ItemKind::Trait(decl) => decl.params.iter().map(|p| (p.name, p.span, Some(p.ty))).collect(),
        _ => Vec::new(),
    }
}

/// A cheap first classification of a parameter kind, made before the other
/// parameters' kinds are known: `type`, `type(...)` and anything not clearly
/// a constant type are type parameters.
fn shallow_class(lower: &mut Lowerer<'_>, kind: Option<ExprId>) -> ParamClass {
    let Some(expr) = kind else {
        return ParamClass::Type;
    };
    let ast = lower.ast();
    match &ast.ast[expr].kind {
        ExprKind::TypeType { .. } => ParamClass::Type,
        ExprKind::Name(_) | ExprKind::Path { .. } => match lower.res.names.get(&expr).copied() {
            Some(Res::Builtin(builtin)) => {
                let is_const = matches!(
                    builtin,
                    Builtin::Bool
                        | Builtin::Char
                        | Builtin::I8
                        | Builtin::I16
                        | Builtin::I32
                        | Builtin::I64
                        | Builtin::U8
                        | Builtin::U16
                        | Builtin::U32
                        | Builtin::U64
                        | Builtin::Int
                        | Builtin::Uint
                );
                if is_const {
                    let before = lower.diagnostics.len();
                    let ty = lower.expect_type(expr);
                    lower.diagnostics.truncate(before);
                    ParamClass::Const(ty)
                } else {
                    ParamClass::Type
                }
            }
            Some(Res::Def(def)) if matches!(lower.db.def(def).kind, DefKind::Enum | DefKind::Const) => {
                let before = lower.diagnostics.len();
                let class = match lower.eval(expr) {
                    Level::Type(ty) if matches!(lower.db.ty(ty), TyKind::Type(_)) => ParamClass::Type,
                    Level::Type(ty) if const_param_ty(lower.db, ty).is_some() => ParamClass::Const(ty),
                    _ => ParamClass::Type,
                };
                lower.diagnostics.truncate(before);
                class
            }
            _ => ParamClass::Type,
        },
        _ => ParamClass::Type,
    }
}

pub(crate) fn generics(db: &mut Db, def: DefId) -> Rc<Generics> {
    let Some((file, item)) = item_of(db, def) else {
        return Rc::new(Generics {
            owner: def,
            params: Vec::new(),
            diagnostics: Vec::new(),
        });
    };
    let decls = param_decls(&file.ast[item]);
    if decls.is_empty() {
        return Rc::new(Generics {
            owner: def,
            params: Vec::new(),
            diagnostics: Vec::new(),
        });
    }
    let mut lower = Lowerer::new(db, def);
    let classes: Vec<ParamClass> = decls
        .iter()
        .map(|(_, _, kind)| shallow_class(&mut lower, *kind))
        .collect();
    lower.own_classes = Some(classes);
    let mut params = Vec::with_capacity(decls.len());
    for (name, span, kind) in decls {
        let kind = match kind {
            None => ParamKind::Type(Vec::new()),
            Some(expr) => {
                let expr_span = file.ast[expr].span;
                match lower.eval(expr) {
                    Level::Type(ty) => match lower.db.ty(ty).clone() {
                        TyKind::Type(bounds) => ParamKind::Type(bounds),
                        TyKind::Error => ParamKind::Type(Vec::new()),
                        _ if const_param_ty(lower.db, ty).is_some() => ParamKind::Const(ty),
                        _ => {
                            let ty = lower.db.display_ty(ty);
                            lower.error(expr_span, SemaErrorKind::BadConstParamType { ty });
                            ParamKind::Type(Vec::new())
                        }
                    },
                    Level::Error => ParamKind::Type(Vec::new()),
                    other => {
                        let found = match other {
                            Level::Const(value, _) => format!("the constant `{}`", lower.db.display_const(&value)),
                            _ => "something that is not a type".to_string(),
                        };
                        lower.error(expr_span, SemaErrorKind::ExpectedType { found });
                        ParamKind::Type(Vec::new())
                    }
                }
            }
        };
        params.push(GenericParamDef { name: name.name, span, kind });
    }
    Rc::new(Generics { owner: def, params, diagnostics: lower.diagnostics })
}

pub(crate) fn fn_sig(db: &mut Db, def: DefId) -> Rc<FnSig> {
    let Some((file, item_id)) = item_of(db, def) else {
        return Rc::new(empty_sig(db));
    };
    let item = &file.ast[item_id];
    let ItemKind::Fn(decl) = &item.kind else {
        return Rc::new(empty_sig(db));
    };
    let in_trait = db.def(def).parent.is_some_and(|p| db.def(p).kind == DefKind::Trait);
    let mut lower = Lowerer::new(db, def);
    check_attrs(&mut lower, item, &["host"], "a function");
    let host = has_attr(lower.db, item, "host");
    let has_body = decl.body.is_some();
    if host && has_body {
        lower.error(decl.name.span, SemaErrorKind::HostWithBody);
    }
    if !host && !has_body && !in_trait {
        lower.error(decl.name.span, SemaErrorKind::MissingBody);
    }
    let mut params = Vec::with_capacity(decl.params.len());
    for (index, param) in decl.params.iter().enumerate() {
        let ty = match param.ty {
            Some(ty) => lower.expect_type(ty),
            None => lower.db.error_ty(),
        };
        let is_type = matches!(lower.db.ty(ty), TyKind::Type(_));
        let comptime = param.comptime || is_type;
        let binding = match lower.res.pats.get(&param.pat) {
            Some(PatRes::Binding(local)) => Some(*local),
            _ => None,
        };
        let name = binding.map(|local| lower.res.locals[local.index()].name.name);
        if comptime && let Some(local) = binding {
            let class = if is_type {
                ParamClass::Type
            } else if const_param_ty(lower.db, ty).is_some() {
                ParamClass::Const(ty)
            } else {
                ParamClass::Opaque
            };
            lower.value_params.push((local, index as u32, class));
        }
        params.push(ParamSig { name, comptime, ty, span: param.span });
    }
    let ret = match decl.ret {
        Some(ret) => lower.expect_type(ret),
        None => lower.db.intern_ty(TyKind::Void),
    };
    let preds = decl.preds.iter().filter_map(|&p| lower.pred(p)).collect();
    Rc::new(FnSig {
        params,
        ret,
        preds,
        host,
        has_body,
        diagnostics: lower.diagnostics,
    })
}

fn empty_sig(db: &mut Db) -> FnSig {
    let ret = db.error_ty();
    FnSig {
        params: Vec::new(),
        ret,
        preds: Vec::new(),
        host: false,
        has_body: false,
        diagnostics: Vec::new(),
    }
}

pub(crate) fn adt(db: &mut Db, def: DefId) -> Rc<AdtDef> {
    let empty = |kind| AdtDef {
        kind,
        fields: Vec::new(),
        variants: Vec::new(),
        backing: None,
        linear: false,
        preds: Vec::new(),
        diagnostics: Vec::new(),
    };
    let Some((file, item_id)) = item_of(db, def) else {
        return Rc::new(empty(AdtKind::Struct));
    };
    let item = &file.ast[item_id];
    let mut lower = Lowerer::new(db, def);
    match &item.kind {
        ItemKind::Struct(decl) | ItemKind::Union(decl) => {
            let kind = if matches!(item.kind, ItemKind::Struct(_)) { AdtKind::Struct } else { AdtKind::Union };
            let what = if kind == AdtKind::Struct { "a struct" } else { "a union" };
            check_attrs(&mut lower, item, &["linear"], what);
            let linear = has_attr(lower.db, item, "linear");
            let mut fields: Vec<FieldDef> = Vec::new();
            for field in &decl.fields {
                if let Some(name) = field.name
                    && fields.iter().any(|f| f.name == Some(name.name))
                {
                    let text = lower.db.name(name.name).to_string();
                    lower.error(name.span, SemaErrorKind::DuplicateMember { name: text });
                    continue;
                }
                let ty = match field.ty {
                    Some(ty) => lower.expect_type(ty),
                    None => lower.db.intern_ty(TyKind::Void),
                };
                fields.push(FieldDef {
                    name: field.name.map(|n| n.name),
                    ty,
                    vis: field.vis,
                    span: field.span,
                });
            }
            let preds = decl.preds.iter().filter_map(|&p| lower.pred(p)).collect();
            Rc::new(AdtDef {
                kind,
                fields,
                variants: Vec::new(),
                backing: None,
                linear,
                preds,
                diagnostics: lower.diagnostics,
            })
        }
        ItemKind::Enum(decl) => {
            check_attrs(&mut lower, item, &[], "an enum");
            let (backing, variants) = lower.variants(Some(def), decl.backing, &decl.variants);
            let variants = variants
                .into_iter()
                .map(|(name, value, span)| VariantDef { name, value, span })
                .collect();
            Rc::new(AdtDef {
                kind: AdtKind::Enum,
                fields: Vec::new(),
                variants,
                backing: Some(backing),
                linear: false,
                preds: Vec::new(),
                diagnostics: lower.diagnostics,
            })
        }
        _ => Rc::new(empty(AdtKind::Struct)),
    }
}

pub(crate) fn trait_def(db: &mut Db, def: DefId) -> Rc<TraitDef> {
    let Some((file, item_id)) = item_of(db, def) else {
        return Rc::new(TraitDef {
            supers: Vec::new(),
            preds: Vec::new(),
            methods: Vec::new(),
            consts: Vec::new(),
            diagnostics: Vec::new(),
        });
    };
    let item = &file.ast[item_id];
    let ItemKind::Trait(decl) = &item.kind else {
        return Rc::new(TraitDef {
            supers: Vec::new(),
            preds: Vec::new(),
            methods: Vec::new(),
            consts: Vec::new(),
            diagnostics: Vec::new(),
        });
    };
    let member_defs = members(db, def);
    let mut lower = Lowerer::new(db, def);
    check_attrs(&mut lower, item, &[], "a trait");
    let supers = match decl.supers {
        Some(expr) => lower.constraint(expr).unwrap_or_default(),
        None => Vec::new(),
    };
    let preds = decl.preds.iter().filter_map(|&p| lower.pred(p)).collect();
    let mut methods: Vec<(Symbol, DefId)> = Vec::new();
    let mut consts: Vec<AssocConst> = Vec::new();
    for member in member_defs {
        let data = lower.db.def(member).clone();
        let Some(name) = data.name else {
            continue;
        };
        if methods.iter().any(|(n, _)| *n == name) || consts.iter().any(|c| c.name == name) {
            let text = lower.db.name(name).to_string();
            lower.error(data.name_span, SemaErrorKind::DuplicateMember { name: text });
            continue;
        }
        match data.kind {
            DefKind::Fn => methods.push((name, member)),
            DefKind::Const => {
                let ty = lower.db.declared_type(member).ty;
                let has_default = match &file.ast[data.item.expect("members are items")].kind {
                    ItemKind::Const(c) => c.value.is_some(),
                    _ => false,
                };
                consts.push(AssocConst { name, def: member, ty, has_default });
            }
            _ => {}
        }
    }
    Rc::new(TraitDef {
        supers,
        preds,
        methods,
        consts,
        diagnostics: lower.diagnostics,
    })
}

/// The constructor at the head of an impl's self type, used for coherence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Head {
    Adt(DefId),
    Intrinsic(Intrinsic),
    Primitive(u8),
    Owned,
    Raw,
    Ref,
    RefMut,
    RefStatic,
    Optional,
    Array,
    Slice,
    Fn(usize),
}

/// The head constructor of `ty` and its direct arguments, or `None` if `ty`
/// is not a type constructor applied to something.
fn head_of(db: &Db, ty: Ty) -> Option<(Head, Vec<GenericArg>)> {
    let arg = |t: Ty| GenericArg::Type(t);
    Some(match db.ty(ty) {
        TyKind::Bool => (Head::Primitive(0), Vec::new()),
        TyKind::Char => (Head::Primitive(1), Vec::new()),
        TyKind::Void => (Head::Primitive(2), Vec::new()),
        TyKind::Never => (Head::Primitive(3), Vec::new()),
        TyKind::Str => (Head::Primitive(4), Vec::new()),
        TyKind::Int(int) => (Head::Primitive(10 + (*int as u8)), Vec::new()),
        TyKind::Float(float) => (Head::Primitive(30 + (*float as u8)), Vec::new()),
        TyKind::Adt { def, args } => (Head::Adt(*def), args.clone()),
        TyKind::Intrinsic { kind, args } => (Head::Intrinsic(*kind), args.iter().map(|&a| arg(a)).collect()),
        TyKind::Owned(inner) => (Head::Owned, vec![arg(*inner)]),
        TyKind::Raw(inner) => (Head::Raw, vec![arg(*inner)]),
        TyKind::Ref(inner) => (Head::Ref, vec![arg(*inner)]),
        TyKind::RefMut(inner) => (Head::RefMut, vec![arg(*inner)]),
        TyKind::RefStatic(inner) => (Head::RefStatic, vec![arg(*inner)]),
        TyKind::Optional(inner) => (Head::Optional, vec![arg(*inner)]),
        TyKind::Slice(inner) => (Head::Slice, vec![arg(*inner)]),
        TyKind::Array(elem, len) => (Head::Array, vec![arg(*elem), GenericArg::Const(len.clone())]),
        TyKind::Fn { params, ret } => {
            let mut args: Vec<GenericArg> = params.iter().map(|&p| arg(p)).collect();
            args.push(arg(*ret));
            (Head::Fn(params.len()), args)
        }
        _ => return None,
    })
}

/// The parameter of `owner` that `arg` is, if it is exactly one.
fn arg_param(db: &Db, arg: &GenericArg, owner: DefId) -> Option<u32> {
    let var = match arg {
        GenericArg::Type(ty) => match db.ty(*ty) {
            TyKind::Param(var) => *var,
            _ => return None,
        },
        GenericArg::Const(Const::Param(var)) => *var,
        GenericArg::Const(Const::Int(poly)) => {
            let mut terms = poly.terms();
            match (terms.next(), terms.next()) {
                (Some((monomial, 1)), None) if monomial.len() == 1 => monomial[0],
                _ => return None,
            }
        }
        GenericArg::Const(_) => return None,
    };
    match var {
        ConstVar::Generic { owner: o, index } if o == owner => Some(index),
        _ => None,
    }
}

/// Every parameter of `owner` that appears anywhere in `arg`.
fn params_in(db: &Db, arg: &GenericArg, owner: DefId, out: &mut Vec<u32>) {
    let mut note = |var: ConstVar| {
        if let ConstVar::Generic { owner: o, index } = var
            && o == owner
            && !out.contains(&index)
        {
            out.push(index);
        }
    };
    match arg {
        GenericArg::Const(Const::Param(var)) => note(*var),
        GenericArg::Const(Const::Int(poly)) => {
            for (monomial, _) in poly.terms() {
                for &var in monomial {
                    note(var);
                }
            }
        }
        GenericArg::Const(_) => {}
        GenericArg::Type(ty) => {
            let children: Vec<GenericArg> = match db.ty(*ty) {
                TyKind::Param(var) => {
                    note(*var);
                    Vec::new()
                }
                TyKind::Adt { args, .. } => args.clone(),
                TyKind::Intrinsic { args, .. } => args.iter().map(|&a| GenericArg::Type(a)).collect(),
                TyKind::Owned(t)
                | TyKind::Raw(t)
                | TyKind::Ref(t)
                | TyKind::RefMut(t)
                | TyKind::RefStatic(t)
                | TyKind::Optional(t)
                | TyKind::Slice(t) => vec![GenericArg::Type(*t)],
                TyKind::Projection { base, .. } => vec![GenericArg::Type(*base)],
                TyKind::Array(t, len) => vec![GenericArg::Type(*t), GenericArg::Const(len.clone())],
                TyKind::Fn { params, ret } => params
                    .iter()
                    .chain(std::iter::once(ret))
                    .map(|&t| GenericArg::Type(t))
                    .collect(),
                TyKind::Struct(fields) | TyKind::Union(fields) => {
                    fields.iter().map(|f| GenericArg::Type(f.ty)).collect()
                }
                TyKind::Dyn(bounds) | TyKind::Type(bounds) => {
                    bounds.iter().flat_map(|b| b.args.iter().cloned()).collect()
                }
                _ => Vec::new(),
            };
            for child in children {
                params_in(db, &child, owner, out);
            }
        }
    }
}

/// The package a head constructor belongs to: the declaring package for a
/// named type, and `core` for everything built in.
fn head_package(db: &Db, head: Head) -> crate::resolve::PackageId {
    match head {
        Head::Adt(def) => db.def(def).package,
        _ => db.core_package(),
    }
}

pub(crate) fn impl_header(db: &mut Db, def: DefId) -> Rc<ImplHeader> {
    let Some((file, item_id)) = item_of(db, def) else {
        let self_ty = db.error_ty();
        return Rc::new(ImplHeader {
            trait_ref: None,
            self_ty,
            preds: Vec::new(),
            diagnostics: Vec::new(),
        });
    };
    let item = &file.ast[item_id];
    let ItemKind::Impl(decl) = &item.kind else {
        let self_ty = db.error_ty();
        return Rc::new(ImplHeader {
            trait_ref: None,
            self_ty,
            preds: Vec::new(),
            diagnostics: Vec::new(),
        });
    };
    let package = db.def(def).package;
    let generics = db.generics(def);
    let mut lower = Lowerer::new(db, def);
    check_attrs(&mut lower, item, &[], "an impl");
    lower.in_impl_head = true;
    let self_ty = lower.expect_type(decl.self_ty);
    lower.in_impl_head = false;
    lower.impl_self = Some(self_ty);
    let trait_ref = decl.trait_ref.and_then(|expr| {
        let span = file.ast[expr].span;
        match lower.eval(expr) {
            Level::Trait(trait_def) => {
                let expected = lower.db.generics(trait_def).params.len();
                if expected != 0 {
                    let name = lower.db.def_name(trait_def);
                    lower.error(span, SemaErrorKind::MissingArgs { name, expected });
                    return None;
                }
                Some(super::TraitRef {
                    def: trait_def,
                    args: Vec::new(),
                    bindings: Vec::new(),
                })
            }
            Level::TraitRef(trait_ref) => Some(trait_ref),
            Level::Error => None,
            _ => {
                lower.error(
                    span,
                    SemaErrorKind::ExpectedTrait { found: "something that is not a trait".to_string() },
                );
                None
            }
        }
    });
    let preds = decl.preds.iter().filter_map(|&p| lower.pred(p)).collect();
    let self_span = file.ast[decl.self_ty].span;

    if *lower.db.ty(self_ty) != TyKind::Error {
        match head_of(lower.db, self_ty) {
            None => {
                let ty = lower.db.display_ty(self_ty);
                lower.error(self_span, SemaErrorKind::ImplHeadShape { ty });
            }
            Some((head, args)) => {
                let mut seen: Vec<u32> = Vec::new();
                let mut distinct = true;
                for arg in &args {
                    match arg_param(lower.db, arg, def) {
                        Some(index) if !seen.contains(&index) => seen.push(index),
                        _ => distinct = false,
                    }
                }
                if !distinct {
                    let ty = lower.db.display_ty(self_ty);
                    lower.error(self_span, SemaErrorKind::ImplHeadShape { ty });
                }
                let mut used = seen.clone();
                if let Some(trait_ref) = &trait_ref {
                    for arg in &trait_ref.args {
                        params_in(lower.db, arg, def, &mut used);
                    }
                }
                for (index, param) in generics.params.iter().enumerate() {
                    if !used.contains(&(index as u32)) {
                        let name = lower.db.name(param.name).to_string();
                        lower.error(param.span, SemaErrorKind::UnconstrainedImplParam { name });
                    }
                }
                match &trait_ref {
                    Some(trait_ref) => {
                        let trait_name = lower.db.def_name(trait_ref.def);
                        let computed = lower.db.def(trait_ref.def).package == lower.db.core_package()
                            && matches!(trait_name.as_str(), "Copy" | "Discard");
                        if computed {
                            let span = file.ast[decl.trait_ref.expect("a trait impl names its trait")].span;
                            lower.error(span, SemaErrorKind::ComputedTrait { name: trait_name.clone() });
                        }
                        let trait_local = lower.db.def(trait_ref.def).package == package;
                        let type_local = head_package(lower.db, head) == package;
                        if !trait_local && !type_local {
                            let ty = lower.db.display_ty(self_ty);
                            lower.error(self_span, SemaErrorKind::OrphanImpl { trait_name, ty });
                        }
                    }
                    None => {
                        let local_adt = matches!(head, Head::Adt(d) if lower.db.def(d).package == package);
                        if !local_adt {
                            let ty = lower.db.display_ty(self_ty);
                            lower.error(self_span, SemaErrorKind::InherentImplForeign { ty });
                        }
                    }
                }
            }
        }
    }
    Rc::new(ImplHeader {
        trait_ref,
        self_ty,
        preds,
        diagnostics: lower.diagnostics,
    })
}

pub(crate) fn declared_type(db: &mut Db, def: DefId) -> Rc<DeclaredType> {
    let Some((file, item_id)) = item_of(db, def) else {
        return Rc::new(DeclaredType { ty: None, diagnostics: Vec::new() });
    };
    let item = &file.ast[item_id];
    let in_trait = db.def(def).parent.is_some_and(|p| db.def(p).kind == DefKind::Trait);
    let mut lower = Lowerer::new(db, def);
    let (ty, has_value, name_span) = match &item.kind {
        ItemKind::Const(decl) => {
            check_attrs(&mut lower, item, &[], "a constant");
            (decl.ty, decl.value.is_some(), decl.name.span)
        }
        ItemKind::Global(decl) => {
            check_attrs(&mut lower, item, &[], "a global");
            (decl.ty, true, decl.name.span)
        }
        _ => (None, true, item.span),
    };
    if !has_value && !in_trait {
        lower.error(name_span, SemaErrorKind::ConstWithoutValue);
    }
    let ty = ty.map(|ty| lower.expect_type(ty));
    Rc::new(DeclaredType { ty, diagnostics: lower.diagnostics })
}

pub(crate) fn const_level(db: &mut Db, def: DefId) -> Rc<ConstLevel> {
    let Some((file, item_id)) = item_of(db, def) else {
        return Rc::new(ConstLevel { level: Level::Error, diagnostics: Vec::new() });
    };
    let ItemKind::Const(decl) = &file.ast[item_id].kind else {
        return Rc::new(ConstLevel { level: Level::Error, diagnostics: Vec::new() });
    };
    let Some(value) = decl.value else {
        return Rc::new(ConstLevel { level: Level::Error, diagnostics: Vec::new() });
    };
    let declared = db.declared_type(def).ty;
    let mut lower = Lowerer::new(db, def);
    let level = match declared.map(|ty| (ty, lower.db.ty(ty).clone())) {
        Some((_, TyKind::Type(_))) | None => lower.eval(value),
        Some((ty, _)) if const_param_ty(lower.db, ty).is_some() => {
            let value = lower.eval_const(value, ty);
            let const_ty = const_param_ty(lower.db, ty).expect("checked above");
            Level::Const(value, const_ty)
        }
        Some((ty, _)) => {
            let span = file.ast[value].span;
            let what = format!("a constant of type `{}`", lower.db.display_ty(ty));
            lower.error(span, SemaErrorKind::NeedsInterpreter { what });
            Level::Error
        }
    };
    Rc::new(ConstLevel { level, diagnostics: lower.diagnostics })
}

pub(crate) fn check_impl(db: &mut Db, def: DefId) -> Rc<ImplCheck> {
    let header = db.impl_header(def);
    let member_defs = members(db, def);
    let data = db.def(def).clone();
    let file = data.file;
    let mut diagnostics = Vec::new();
    let mut error = |span: Span, kind: SemaErrorKind| diagnostics.push(Diagnostic::sema(file, span, kind));

    let mut seen: Vec<Symbol> = Vec::new();
    for &member in &member_defs {
        let member_data = db.def(member).clone();
        let Some(name) = member_data.name else {
            continue;
        };
        if seen.contains(&name) {
            error(
                member_data.name_span,
                SemaErrorKind::DuplicateMember { name: db.name(name).to_string() },
            );
        }
        seen.push(name);
        if member_data.kind == DefKind::Const {
            let ast = db.file_ast(member_data.file);
            if let ItemKind::Const(decl) = &ast.ast[member_data.item.expect("members are items")].kind
                && decl.value.is_none()
            {
                error(member_data.name_span, SemaErrorKind::ConstWithoutValue);
            }
        }
    }

    let Some(trait_ref) = header.trait_ref.clone() else {
        return Rc::new(ImplCheck { diagnostics });
    };
    let trait_info = db.trait_def(trait_ref.def);
    let trait_name = db.def_name(trait_ref.def);

    let mut subst = Subst {
        trait_self: Some((trait_ref.def, header.self_ty)),
        ..Subst::default()
    };
    for (index, arg) in trait_ref.args.iter().enumerate() {
        subst.vars.insert(
            ConstVar::Generic { owner: trait_ref.def, index: index as u32 },
            arg.clone(),
        );
    }
    let by_name: HashMap<Symbol, DefId> = member_defs
        .iter()
        .filter_map(|&m| db.def(m).name.map(|n| (n, m)))
        .collect();

    for assoc in &trait_info.consts {
        match by_name.get(&assoc.name) {
            Some(&member) => {
                if let Some(ty) = assoc.ty
                    && matches!(db.ty(ty), TyKind::Type(_))
                {
                    let level = db.const_level(member);
                    match level.as_deref().map(|l| &l.level) {
                        Ok(Level::Type(value)) => {
                            subst.projections.insert(assoc.name, *value);
                        }
                        Ok(Level::Error) | Err(_) => {}
                        Ok(_) => error(
                            db.def(member).name_span,
                            SemaErrorKind::ExpectedType { found: "a constant".to_string() },
                        ),
                    }
                }
            }
            None if !assoc.has_default => error(
                header_span(db, def),
                SemaErrorKind::MissingTraitItem {
                    name: db.name(assoc.name).to_string(),
                    trait_name: trait_name.clone(),
                },
            ),
            None => {}
        }
    }

    for &(name, trait_method) in &trait_info.methods {
        let Some(&impl_method) = by_name.get(&name) else {
            let trait_sig = db.fn_sig(trait_method);
            if !trait_sig.has_body {
                error(
                    header_span(db, def),
                    SemaErrorKind::MissingTraitItem {
                        name: db.name(name).to_string(),
                        trait_name: trait_name.clone(),
                    },
                );
            }
            continue;
        };
        if db.def(impl_method).kind != DefKind::Fn {
            continue;
        }
        let trait_generics = db.generics(trait_method);
        let impl_generics = db.generics(impl_method);
        let span = db.def(impl_method).name_span;
        if trait_generics.params.len() != impl_generics.params.len() {
            error(
                span,
                SemaErrorKind::GenericCountMismatch {
                    name: db.name(name).to_string(),
                    expected: trait_generics.params.len(),
                    found: impl_generics.params.len(),
                },
            );
            continue;
        }
        let mut method_subst = subst.clone();
        for (index, param) in impl_generics.params.iter().enumerate() {
            let var = ConstVar::Generic { owner: impl_method, index: index as u32 };
            let arg = match &param.kind {
                ParamKind::Type(_) => GenericArg::Type(db.intern_ty(TyKind::Param(var))),
                ParamKind::Const(ty) => match db.ty(*ty) {
                    TyKind::Int(_) => GenericArg::Const(Const::Int(super::Poly::var(var))),
                    _ => GenericArg::Const(Const::Param(var)),
                },
            };
            method_subst
                .vars
                .insert(ConstVar::Generic { owner: trait_method, index: index as u32 }, arg);
        }
        let trait_sig = db.fn_sig(trait_method);
        let impl_sig = db.fn_sig(impl_method);
        for index in 0..trait_sig.params.len() {
            let var = ConstVar::Param { owner: impl_method, index: index as u32 };
            let replacement = match impl_sig.params.get(index).map(|p| db.ty(p.ty).clone()) {
                Some(TyKind::Type(_)) => GenericArg::Type(db.intern_ty(TyKind::Param(var))),
                Some(TyKind::Int(_)) => GenericArg::Const(Const::Int(super::Poly::var(var))),
                _ => GenericArg::Const(Const::Param(var)),
            };
            method_subst.vars.insert(
                ConstVar::Param { owner: trait_method, index: index as u32 },
                replacement,
            );
        }
        let expected_params: Vec<Ty> = trait_sig
            .params
            .iter()
            .map(|p| db.subst_ty(p.ty, &method_subst))
            .collect();
        let expected_ret = db.subst_ty(trait_sig.ret, &method_subst);
        let found_params: Vec<Ty> = impl_sig.params.iter().map(|p| p.ty).collect();
        let comptime_matches = trait_sig.params.len() == impl_sig.params.len()
            && trait_sig
                .params
                .iter()
                .zip(&impl_sig.params)
                .all(|(a, b)| a.comptime == b.comptime);
        if expected_params != found_params || expected_ret != impl_sig.ret || !comptime_matches {
            let expected_ty = db.intern_ty(TyKind::Fn { params: expected_params, ret: expected_ret });
            let found_ty = db.intern_ty(TyKind::Fn { params: found_params, ret: impl_sig.ret });
            error(
                span,
                SemaErrorKind::SignatureMismatch {
                    name: db.name(name).to_string(),
                    expected: db.display_ty(expected_ty),
                    found: db.display_ty(found_ty),
                },
            );
        }
    }

    for &member in &member_defs {
        let member_data = db.def(member).clone();
        let Some(name) = member_data.name else {
            continue;
        };
        let in_trait =
            trait_info.methods.iter().any(|(n, _)| *n == name) || trait_info.consts.iter().any(|c| c.name == name);
        if !in_trait {
            error(
                member_data.name_span,
                SemaErrorKind::NotATraitMember {
                    name: db.name(name).to_string(),
                    trait_name: trait_name.clone(),
                },
            );
        }
    }
    Rc::new(ImplCheck { diagnostics })
}

fn header_span(db: &mut Db, def: DefId) -> Span {
    match item_of(db, def) {
        Some((file, item)) => match &file.ast[item].kind {
            ItemKind::Impl(decl) => file.ast[decl.self_ty].span,
            _ => file.ast[item].span,
        },
        None => Span::default(),
    }
}

/// Whether two arguments in impl heads can stand for the same thing: equal,
/// or either one a parameter of its impl.
fn args_overlap(db: &Db, a: &GenericArg, a_owner: DefId, b: &GenericArg, b_owner: DefId) -> bool {
    if arg_param(db, a, a_owner).is_some() || arg_param(db, b, b_owner).is_some() {
        return true;
    }
    match (a, b) {
        (GenericArg::Type(x), GenericArg::Type(y)) => match (head_of(db, *x), head_of(db, *y)) {
            (Some((hx, ax)), Some((hy, ay))) => {
                hx == hy
                    && ax.len() == ay.len()
                    && ax
                        .iter()
                        .zip(&ay)
                        .all(|(p, q)| args_overlap(db, p, a_owner, q, b_owner))
            }
            _ => x == y,
        },
        (GenericArg::Const(x), GenericArg::Const(y)) => x == y,
        _ => false,
    }
}

pub(crate) fn trait_impls(db: &mut Db, trait_def: DefId) -> Rc<TraitImpls> {
    let mut impls = Vec::new();
    let packages: Vec<_> = db.packages().collect();
    for package in packages {
        let items = db.package_items(package);
        for &def in &items.defs {
            if db.def(def).kind != DefKind::Impl {
                continue;
            }
            let header = db.impl_header(def);
            if header.trait_ref.as_ref().is_some_and(|t| t.def == trait_def) {
                impls.push(def);
            }
        }
    }
    impls.sort();
    let mut diagnostics = Vec::new();
    for (later_index, &later) in impls.iter().enumerate() {
        let later_header = db.impl_header(later);
        let later_args: Vec<GenericArg> = later_header
            .trait_ref
            .as_ref()
            .map(|t| t.args.clone())
            .unwrap_or_default();
        for &earlier in &impls[..later_index] {
            let earlier_header = db.impl_header(earlier);
            let earlier_args: Vec<GenericArg> = earlier_header
                .trait_ref
                .as_ref()
                .map(|t| t.args.clone())
                .unwrap_or_default();
            let self_overlaps = args_overlap(
                db,
                &GenericArg::Type(later_header.self_ty),
                later,
                &GenericArg::Type(earlier_header.self_ty),
                earlier,
            );
            let args_overlap_all = later_args.len() == earlier_args.len()
                && later_args
                    .iter()
                    .zip(&earlier_args)
                    .all(|(a, b)| args_overlap(db, a, later, b, earlier));
            if self_overlaps && args_overlap_all {
                let span = header_span(db, later);
                let file = db.def(later).file;
                let trait_name = db.def_name(trait_def);
                let ty = db.display_ty(later_header.self_ty);
                diagnostics.push(Diagnostic::sema(
                    file,
                    span,
                    SemaErrorKind::OverlappingImpl { trait_name, ty },
                ));
                break;
            }
        }
    }
    Rc::new(TraitImpls { impls, diagnostics })
}

impl Generics {
    /// The parameters as arguments to themselves, as in `Grid(T, N)` inside
    /// `Grid`'s own declaration.
    pub fn identity_args(&self, db: &mut Db) -> Vec<GenericArg> {
        (0..self.params.len())
            .map(|index| {
                let var = ConstVar::Generic { owner: self.owner, index: index as u32 };
                match &self.params[index].kind {
                    ParamKind::Type(_) => GenericArg::Type(db.intern_ty(TyKind::Param(var))),
                    ParamKind::Const(ty) => match db.ty(*ty) {
                        TyKind::Int(_) => GenericArg::Const(Const::Int(super::Poly::var(var))),
                        _ => GenericArg::Const(Const::Param(var)),
                    },
                }
            })
            .collect()
    }
}

impl Pred {
    pub fn display(&self, db: &Db) -> String {
        let bounds: Vec<String> = self.bounds.iter().map(|b| db.display_trait_ref(b)).collect();
        format!("{} is type({})", db.display_ty(self.ty), bounds.join(", "))
    }
}
