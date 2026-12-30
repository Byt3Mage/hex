//! What each declaration says, in types: its parameters, its signature, its
//! fields. Each is worked out once, when first asked for (`Db`), by lowering
//! what is written (`lower`), and holds the errors found on the way.

use std::rc::Rc;

use hex_syntax::{ast::*, list::List, span::Span, symbol::Symbol};

use super::{
    TypeErrorKind,
    lower::{Lower, Unwritten},
    subst::Subst,
    ty::{
        Arg, Bounds, Field, FnMarks, GenericId, Origin, OriginPart, TraitRef, TraitRefId, TyId, TyKind, Types, ValueId,
    },
    value::Value,
};
use crate::{
    db::Db,
    diagnostics::{Diagnostic, Reported},
    resolve::{DefId, DefKind, Vis},
    target::Features,
};

/// Something written with arguments, to be checked against what is asked of
/// them.
#[derive(Clone, Copy, Debug)]
pub enum Written {
    /// A declaration other than a trait.
    Args {
        def: DefId,
        args: List<Arg>,
    },
    Trait(TraitRefId),
    /// A type before the name of an associated type, which the trait gives it.
    Implements {
        of: TyId,
        by: TraitRefId,
    },
    /// The type of the lanes of a vector.
    Lane(TyId),
    /// Traits that are listed together.
    Bounds(List<TraitRefId>),
    /// What a function type with a calling convention passes.
    Foreign {
        params: List<TyId>,
        ret: TyId,
    },
}

impl Written {
    /// Whether some argument in it is not known yet, or is a closure, of which it is not
    /// known yet what it captures.
    pub fn is_open(self, types: &Types) -> bool {
        let is_open = |arg: Arg| types.has_vars(arg) || types.has_closures(arg);
        let any = |args: List<Arg>| types.list(args).iter().any(|&arg| is_open(arg));
        let any_in = |id: TraitRefId| {
            let trait_ref = types.trait_ref(id);
            any(trait_ref.args) || types.list(trait_ref.fixed).iter().any(|&(_, arg)| is_open(arg))
        };
        match self {
            Written::Args { args, .. } => any(args),
            Written::Trait(id) => any_in(id),
            Written::Implements { of, by } => is_open(Arg::Ty(of)) || any_in(by),
            Written::Lane(ty) => is_open(Arg::Ty(ty)),
            Written::Bounds(traits) => types.list(traits).iter().any(|&id| any_in(id)),
            Written::Foreign { params, ret } => {
                let mut parts = types.list(params).iter().chain([&ret]);
                parts.any(|&ty| is_open(Arg::Ty(ty)))
            }
        }
    }

    /// The same, with what `f` gives for each argument in it. `cx` has the types.
    pub fn map<C: AsMut<Types>>(self, cx: &mut C, f: &mut dyn FnMut(&mut C, Arg) -> Arg) -> Written {
        match self {
            Written::Args { def, args } => Written::Args { def, args: map_args(cx, args, f) },
            Written::Trait(id) => Written::Trait(map_trait(cx, id, f)),
            Written::Implements { of, by } => Written::Implements { of: map_ty(cx, of, f), by: map_trait(cx, by, f) },
            Written::Lane(ty) => Written::Lane(map_ty(cx, ty, f)),
            Written::Bounds(traits) => {
                let traits = cx.as_mut().list(traits).to_vec();
                let traits: Vec<_> = traits.into_iter().map(|id| map_trait(cx, id, f)).collect();
                Written::Bounds(cx.as_mut().list_of(&traits))
            }
            Written::Foreign { params, ret } => {
                let params = cx.as_mut().list(params).to_vec();
                let params: Vec<TyId> = params.into_iter().map(|ty| map_ty(cx, ty, f)).collect();
                Written::Foreign {
                    params: cx.as_mut().list_of(&params),
                    ret: map_ty(cx, ret, f),
                }
            }
        }
    }
}

fn map_ty<C>(cx: &mut C, ty: TyId, f: &mut dyn FnMut(&mut C, Arg) -> Arg) -> TyId {
    match f(cx, Arg::Ty(ty)) {
        Arg::Ty(ty) => ty,
        _ => unreachable!("a type stays one"),
    }
}

fn map_args<C: AsMut<Types>>(cx: &mut C, args: List<Arg>, f: &mut dyn FnMut(&mut C, Arg) -> Arg) -> List<Arg> {
    let args = cx.as_mut().list(args).to_vec();
    let args: Vec<Arg> = args.into_iter().map(|arg| f(cx, arg)).collect();
    cx.as_mut().list_of(&args)
}

fn map_trait<C: AsMut<Types>>(cx: &mut C, id: TraitRefId, f: &mut dyn FnMut(&mut C, Arg) -> Arg) -> TraitRefId {
    let trait_ref = cx.as_mut().trait_ref(id);
    let args = map_args(cx, trait_ref.args, f);
    let mut fixed = cx.as_mut().list(trait_ref.fixed).to_vec();
    for (_, arg) in &mut fixed {
        *arg = f(cx, *arg);
    }
    let fixed = cx.as_mut().list_of(&fixed);
    cx.as_mut().intern_trait_ref(TraitRef { args, fixed, ..trait_ref })
}

/// What lowering part of a declaration found.
#[derive(Clone, Debug, Default)]
pub struct Notes {
    pub diagnostics: Vec<Diagnostic>,
    pub written: Vec<(Span, Written)>,
}

/// A parameter known at compile time.
#[derive(Clone, Copy, Debug)]
pub struct GenericParam {
    pub name: Ident,
    pub kind: ParamKind,
    /// For a comptime parameter of a function, its position among the
    /// function's `(...)` parameters.
    pub position: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamKind {
    Type(Bounds),
    /// A value of this type.
    Value(TyId),
    /// `outlives` is empty when nothing is said.
    Origin {
        outlives: Origin,
    },
}

/// What a `where` states, which holds inside the item (spec 7.4.4).
#[derive(Clone, Copy, Debug)]
pub enum Fact {
    /// `P: K`
    Bound { assoc: TyId, bounds: Bounds },
    /// `A == B`, with `assoc` an associated type.
    Equal { assoc: TyId, to: TyId },
    /// `'a: 'b`
    Outlives { origin: Origin, outlived: Origin },
}

#[derive(Clone, Debug, Default)]
pub struct Generics {
    pub params: Vec<GenericParam>,
    pub facts: Vec<Fact>,
    pub notes: Notes,
}

/// The parameters of a declaration that are known so far.
#[derive(Debug)]
pub struct PartialGenerics {
    owner: DefId,
    params: Vec<GenericParam>,
}

#[derive(Clone, Debug)]
pub struct Signature {
    /// Those of the function as a value.
    pub marks: FnMarks,
    /// Why it is `unsafe` though it is not written so: it is for processors with these. Code
    /// that is for them too may call it (spec 14.1.7).
    pub needs: Features,
    /// The types of the run-time parameters.
    pub params: Vec<TyId>,
    /// For each run-time parameter, the paths of the only fields it is used
    /// for behind its reference, or none when all may be (spec 10.12).
    pub used: Vec<List<List<Field>>>,
    /// It takes more arguments after the parameters (spec 10.22.16).
    pub variadic: bool,
    pub ret: TyId,
    /// What each `some(...)` in the result says, by index.
    pub opaques: Vec<Bounds>,
    pub notes: Notes,
}

#[derive(Clone, Copy, Debug)]
pub struct FieldTy {
    pub name: Field,
    pub ty: TyId,
    pub vis: Vis,
    pub span: Span,
}

/// The inside of a struct or union.
#[derive(Clone, Debug, Default)]
pub struct Fields {
    pub fields: Vec<FieldTy>,
    /// The value of each variant's tag, for a union with one.
    pub tags: Vec<i128>,
    /// The type before the name: a packed struct's, or a union's tag, which
    /// is `u32` when it is not written.
    pub backing: Option<TyId>,
    pub raw: bool,
    /// It may hold values of its tag's type that no variant has (spec 5.3.8).
    pub open: bool,
    pub repr: Repr,
    pub notes: Notes,
}

/// What the `#[repr(...)]`s of a type say (spec 4.6.14).
#[derive(Clone, Copy, Debug, Default)]
pub struct Repr {
    /// The first of them.
    pub span: Option<Span>,
    /// The layout is C's.
    pub c: bool,
    /// A `usize`, which may depend on the parameters of the type.
    pub align: Option<ValueId>,
}

#[derive(Clone, Debug, Default)]
pub struct TraitItem {
    pub supers: List<TraitRefId>,
    /// What a type that implements it outlives (spec 5.6.9); empty for
    /// nothing.
    pub outlives: Origin,
    pub is_unsafe: bool,
    pub notes: Notes,
}

#[derive(Clone, Debug)]
pub struct ImplHeader {
    pub self_ty: TyId,
    /// `None` for an inherent impl, and for a trait with an error.
    pub trait_ref: Option<TraitRef>,
    pub inherent: bool,
    pub is_unsafe: bool,
    pub notes: Notes,
}

/// A constant or a static.
#[derive(Clone, Debug, Default)]
pub struct ConstItem {
    pub kind: ConstKind,
    pub notes: Notes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum ConstKind {
    /// A type, with the bounds declared for it. `value` is `None` when it is
    /// abstract, in a trait.
    Type { bounds: Bounds, value: Option<TyId> },
    /// A value of the type `ty`.
    Value {
        ty: TyId,
        value: Option<super::ty::ValueId>,
    },
    /// A value whose type only the value tells.
    #[default]
    Inferred,
    /// It has an error that is reported.
    Failed(Reported),
}

impl Signature {
    /// Stands in for a signature with an error.
    pub(crate) fn failed(db: &mut Db, reported: Reported) -> Signature {
        Signature {
            marks: FnMarks::default(),
            needs: Features::NONE,
            params: Vec::new(),
            used: Vec::new(),
            variadic: false,
            ret: db.types.error(reported),
            opaques: Vec::new(),
            notes: Notes::default(),
        }
    }
}

impl ImplHeader {
    /// Stands in for a header with an error.
    pub(crate) fn failed(db: &mut Db, reported: Reported) -> ImplHeader {
        ImplHeader {
            self_ty: db.types.error(reported),
            trait_ref: None,
            inherent: false,
            is_unsafe: false,
            notes: Notes::default(),
        }
    }
}

impl Db {
    /// The declaration of `def`, with the tree it is in.
    pub(crate) fn decl(&mut self, def: DefId) -> Option<(Rc<crate::db::ParsedFile>, ItemKind)> {
        let data = *self.def(def);
        let parsed = self.file_ast(data.file);
        let kind = parsed.ast[data.item?].kind;
        Some((parsed, kind))
    }

    /// The parameter `param`, unless its declaration is still being worked
    /// out and has not got that far.
    pub fn generic_param(&mut self, param: GenericId) -> Option<GenericParam> {
        let index = param.index as usize;
        if let Some(partial) = self.partial_generics(param.owner) {
            return partial.params.get(index).copied();
        }
        self.generics(param.owner).params.get(index).copied()
    }

    /// The type of the value parameter of `owner` at `index`, when it is one.
    pub fn value_param_ty(&mut self, owner: DefId, index: usize) -> Option<TyId> {
        match self.generic_param(GenericId { owner, index: index as u32 })?.kind {
            ParamKind::Value(ty) => Some(ty),
            _ => None,
        }
    }

    pub fn param_name(&self, param: GenericId) -> String {
        if param.index == GenericId::SELF {
            return "Self".to_string();
        }
        let known = self.generics.done(param.owner).map(|generics| &generics.params);
        let params = known.or_else(|| Some(&self.partial_generics(param.owner)?.params));
        match params.and_then(|params| params.get(param.index as usize)) {
            Some(param) => self.text(param.name.name).to_string(),
            None => format!("#{}", param.index),
        }
    }

    fn partial_generics(&self, owner: DefId) -> Option<&PartialGenerics> {
        self.partial_generics
            .iter()
            .rev()
            .find(|partial| partial.owner == owner)
    }

    /// The parameters a member of a trait or impl has in all, each as an
    /// argument for itself: `Self` in a trait, those of the trait or impl,
    /// and its own.
    pub fn member_args(&mut self, member: DefId) -> List<Arg> {
        if let Some(own) = self.instance_args(member) {
            return own;
        }
        let member = self.env_of(member);
        let mut args = Vec::new();
        if let Some(parent) = self.impl_or_trait(member) {
            if self.def(parent).kind == DefKind::Trait {
                args.push(Arg::Ty(self.types.intern(TyKind::Param(GenericId::self_of(parent)))));
            }
            let own = self.identity_args(parent);
            args.extend_from_slice(self.types.list(own));
        }
        let own = self.identity_args(member);
        args.extend_from_slice(self.types.list(own));
        self.types.list_of(&args)
    }

    /// `member_args` with their origins erased, as the types in a body are.
    pub fn erased_member_args(&mut self, member: DefId) -> List<Arg> {
        let args = self.member_args(member);
        let mut args = self.types.list(args).to_vec();
        for arg in &mut args {
            *arg = self.types.erase_arg(*arg);
        }
        self.types.list_of(&args)
    }

    /// Puts `args`, in the order of `member_args`, in place of the parameters.
    pub fn member_subst(&mut self, member: DefId, args: List<Arg>) -> Subst {
        let member = self.written_as(member);
        let args = self.types.list(args).to_vec();
        let mut rest = &args[..];
        let mut subst = Subst::default();
        if let Some(parent) = self.impl_or_trait(member) {
            let mut self_ty = None;
            if let (DefKind::Trait, Some((&Arg::Ty(ty), more))) = (self.def(parent).kind, rest.split_first()) {
                self_ty = Some(ty);
                rest = more;
            }
            let count = self.param_shapes(parent).len().min(rest.len());
            let (own, more) = rest.split_at(count);
            rest = more;
            let own = self.types.list_of(own);
            subst = match self_ty {
                Some(ty) => Subst::of_trait(parent, own, ty),
                None => Subst::of(parent, own),
            };
        }
        let own = self.types.list_of(rest);
        subst.and(member, own)
    }

    /// Where the argument for `param` is among those of `member`.
    pub fn member_index(&mut self, member: DefId, param: GenericId) -> Option<u32> {
        let member = self.written_as(member);
        let mut before = 0;
        if let Some(parent) = self.impl_or_trait(member) {
            before = u32::from(self.def(parent).kind == DefKind::Trait);
            if param.owner == parent {
                return Some(if param.index == GenericId::SELF { 0 } else { before + param.index });
            }
            before += self.param_shapes(parent).len() as u32;
        }
        (param.owner == member).then_some(before + param.index)
    }

    /// The trait or impl that `def` is a member of.
    pub fn impl_or_trait(&self, def: DefId) -> Option<DefId> {
        let parent = self.def(def).parent?;
        match self.def(parent).kind {
            DefKind::Trait | DefKind::Impl => Some(parent),
            _ => None,
        }
    }

    /// The parameters of `owner`, each as an argument for itself.
    pub fn identity_args(&mut self, owner: DefId) -> List<Arg> {
        let shapes = self.param_shapes(owner);
        let mut args = Vec::with_capacity(shapes.len());
        for (index, shape) in shapes.iter().enumerate() {
            let id = GenericId { owner, index: index as u32 };
            args.push(match shape {
                ParamKind::Type(_) => Arg::Ty(self.types.intern(TyKind::Param(id))),
                ParamKind::Value(_) => Arg::Value(super::subst::param_value(&mut self.types, id)),
                ParamKind::Origin { .. } => Arg::Origin(self.types.list_of(&[OriginPart::Generic(id)])),
            });
        }
        self.types.list_of(&args)
    }

    /// The members of the trait, impl, or `extern` block `parent`.
    pub fn members(&mut self, parent: DefId) -> Vec<DefId> {
        let items = self.package_items(self.def(parent).package);
        items.members.get(&parent).cloned().unwrap_or_default()
    }

    /// Whether the attribute `name` is on the declaration `def`.
    pub fn has_attr(&mut self, def: DefId, name: &str) -> bool {
        let def = *self.def(def);
        let Some(item) = def.item else { return false };
        let parsed = self.file_ast(def.file);
        let attrs = parsed.ast.list(parsed.ast[item].attrs);
        attrs.iter().any(|attr| self.text(attr.name.name) == name)
    }

    /// The name that the attribute `name` of `def` is given, as the `add` of
    /// `#[intrinsic(add)]`.
    pub fn attr_name(&mut self, def: DefId, name: &str) -> Option<Symbol> {
        let def = *self.def(def);
        let parsed = self.file_ast(def.file);
        let attrs = parsed.ast.list(parsed.ast[def.item?].attrs);
        let attr = attrs.iter().find(|attr| self.text(attr.name.name) == name)?;
        match parsed.ast.list(attr.args) {
            &[AttrArg::Name { name, .. }] => Some(name.name),
            _ => None,
        }
    }

    /// The text that the attribute `name` of `def` is given, as the `Reset` of
    /// `#[unsafe(export_name("Reset"))]`.
    pub fn attr_text(&mut self, def: DefId, name: &str) -> Option<String> {
        let def = *self.def(def);
        let parsed = self.file_ast(def.file);
        let attrs = parsed.ast.list(parsed.ast[def.item?].attrs);
        let attr = attrs.iter().find(|attr| self.text(attr.name.name) == name)?;
        match parsed.ast.list(attr.args) {
            &[AttrArg::Lit { lit: Lit::Str(text), .. }] => Some(self.text(text).to_string()),
            _ => None,
        }
    }

    /// The features that `#[target_feature]` says the function `def` is for. A name that is none
    /// has an error of its own.
    pub(crate) fn target_features(&mut self, def: DefId) -> Features {
        let def = *self.def(def);
        let Some(item) = def.item else { return Features::NONE };
        let parsed = self.file_ast(def.file);
        let attrs = parsed.ast.list(parsed.ast[item].attrs).iter();
        let own = attrs.filter(|attr| self.text(attr.name.name) == "target_feature");
        let names = own
            .flat_map(|attr| parsed.ast.list(attr.args))
            .filter_map(|arg| match arg {
                AttrArg::Name { name, .. } => Features::named(self.text(name.name)),
                AttrArg::Lit { .. } | AttrArg::Path(_) => None,
            });
        names.fold(Features::NONE, Features::and)
    }

    /// The calling convention of the `extern` block that declares `def`, when
    /// one does.
    pub fn foreign_abi(&mut self, def: DefId) -> Option<Symbol> {
        let parent = self.def(def).parent?;
        if self.def(parent).kind != DefKind::Foreign {
            return None;
        }
        match self.decl(parent)? {
            (_, ItemKind::Foreign(block)) => Some(block.abi.name),
            _ => None,
        }
    }

    /// The member of `parent` with this name and kind.
    pub fn member(&mut self, parent: DefId, name: Symbol, kind: DefKind) -> Option<DefId> {
        let items = self.package_items(self.def(parent).package);
        let mut members = items.members.get(&parent)?.iter().copied();
        members.find(|&member| {
            let def = self.def(member);
            (def.kind == kind) && def.name.is_some_and(|own| own.name == name)
        })
    }

    /// Whether a member of a trait gives something its impls may leave out: a
    /// body or a value.
    pub fn has_default(&mut self, member: DefId) -> bool {
        match self.decl(member) {
            Some((_, ItemKind::Fn(decl))) => decl.body.is_some(),
            Some((_, ItemKind::Const(decl))) => decl.value.is_some(),
            _ => false,
        }
    }
}

/// The parameters an item declares in its `<...>`, or in the `(...)` of a
/// type, trait, or constant, and its `where`.
pub fn declared_params(kind: &ItemKind) -> (List<hex_syntax::ast::GenericParam>, List<WherePred>) {
    match kind {
        ItemKind::Fn(decl) => (decl.generics, decl.preds),
        ItemKind::Struct(decl) | ItemKind::Union(decl) => (decl.params, decl.preds),
        ItemKind::Trait(decl) => (decl.params, decl.preds),
        ItemKind::Impl(decl) => (decl.generics, decl.preds),
        ItemKind::Const(decl) => (decl.params, List::EMPTY),
        ItemKind::Static(_)
        | ItemKind::Use(_)
        | ItemKind::Mod(_)
        | ItemKind::ForeignType(_)
        | ItemKind::Foreign(_)
        | ItemKind::Macro(_)
        | ItemKind::Comptime(_) => (List::EMPTY, List::EMPTY),
    }
}

/// What each parameter is, without its bounds, which may be written with the
/// declaration itself.
pub(crate) fn param_shapes(db: &mut Db, def: DefId) -> Vec<ParamKind> {
    let Some((parsed, kind)) = db.decl(def) else { return Vec::new() };
    let comptime = match &kind {
        ItemKind::Fn(decl) => decl.comptime_generics(&parsed.ast).count(),
        _ => 0,
    };
    let count = declared_params(&kind).0.len() + comptime;
    let mut lower = Lower::new(db, def, Unwritten::Error);
    (0..count)
        .map(|index| lower.shape(GenericId { owner: def, index: index as u32 }))
        .collect()
}

pub(crate) fn generics(db: &mut Db, def: DefId) -> Generics {
    let Some((parsed, kind)) = db.decl(def) else { return Generics::default() };
    let ast = &parsed.ast;
    let (params, preds) = declared_params(&kind);
    let decl_fn = match kind {
        ItemKind::Fn(decl) => Some(decl),
        _ => None,
    };
    let mut comptime: Vec<(u32, Ident, Option<ExprId>)> = Vec::new();
    if let Some(decl) = &decl_fn {
        for (position, param, name) in decl.comptime_generics(ast) {
            comptime.push((position as u32, name, param.ty));
        }
    }

    // A bound may name what the parameters before it have, so each is put
    // where `generic_param` finds it as soon as it is known.
    db.partial_generics
        .push(PartialGenerics { owner: def, params: Vec::new() });
    let mut lower = Lower::new(db, def, Unwritten::Error);
    if let Some(decl) = &decl_fn {
        lower.enter_signature(decl);
    }
    let known = |lower: &mut Lower, param: GenericParam| {
        if let Some(partial) = lower.db.partial_generics.last_mut() {
            partial.params.push(param);
        }
    };
    for param in ast.list(params) {
        let kind = match param.kind {
            GenericKind::Value(ty) => lower.param_kind(ty),
            GenericKind::Origin { .. } => ParamKind::Origin { outlives: List::EMPTY },
        };
        if let (ParamKind::Value(ty), None, GenericKind::Value(Some(expr))) = (kind, &decl_fn, param.kind) {
            lower.check_arg_kind(expr, ty);
        }
        known(&mut lower, GenericParam { name: param.name, kind, position: None });
    }
    for (position, name, ty) in comptime {
        // Its value is static data (spec 10.18.5).
        lower.unwritten = Unwritten::Static;
        let kind = lower.param_kind(ty);
        lower.unwritten = Unwritten::Error;
        known(&mut lower, GenericParam { name, kind, position: Some(position) });
    }
    // The origin after `'a:` may be that of a parameter of the function, whose
    // type may name any of these.
    for (index, param) in ast.list(params).iter().enumerate() {
        if let GenericKind::Origin { outlives: Some(origin) } = param.kind {
            let outlives = lower.origin(origin);
            if let Some(partial) = lower.db.partial_generics.last_mut() {
                partial.params[index].kind = ParamKind::Origin { outlives };
            }
        }
    }
    let mut out = Generics::default();
    for pred in ast.list(preds) {
        lower.pred(*pred, &mut out);
    }
    out.notes = lower.notes;
    out.params = db.partial_generics.pop().map_or(Vec::new(), |partial| partial.params);
    out
}

pub(crate) fn signature(db: &mut Db, def: DefId) -> Signature {
    let decl = match db.decl(def) {
        Some((_, ItemKind::Fn(decl))) => decl,
        _ => unreachable!("only a function has a signature"),
    };
    let mut lower = Lower::new(db, def, Unwritten::Error);
    lower.enter_signature(&decl);
    let params = lower.signature_params();
    let used = lower.used_fields(&decl, &params);
    // An opaque type is chosen by a body, or by each impl of a trait.
    let parent = lower.db.impl_or_trait(def);
    let in_trait = parent.is_some_and(|parent| lower.db.def(parent).kind == DefKind::Trait);
    if decl.body.is_some() || in_trait {
        lower.opaques = Some(Vec::new());
    }
    lower.unwritten = Unwritten::Result;
    let ret = lower.result(decl.ret);
    let mut marks = super::lower::marks(decl.quals);
    if let Some(abi) = lower.db.foreign_abi(def) {
        marks = FnMarks { is_unsafe: true, abi: Some(abi) };
    }
    let needs = if marks.is_unsafe { Features::NONE } else { lower.db.target_features(def) };
    marks.is_unsafe |= !needs.is_empty();
    Signature {
        marks,
        needs,
        params,
        used,
        variadic: decl.variadic,
        ret,
        opaques: lower.opaques.take().unwrap_or_default(),
        notes: lower.notes,
    }
}

pub(crate) fn fields(db: &mut Db, def: DefId) -> Fields {
    let Some((parsed, kind)) = db.decl(def) else { return Fields::default() };
    let ast = &parsed.ast;
    let module = db.def(def).module;
    let mut lower = Lower::new(db, def, Unwritten::Field);
    let mut out = Fields::default();
    match kind {
        ItemKind::Struct(decl) | ItemKind::Union(decl) => {
            let is_struct = matches!(kind, ItemKind::Struct(_));
            out.raw = decl.raw;
            out.open = decl.open;
            if let Some(item) = lower.db.def(def).item {
                out.repr = lower.repr(ast[item].attrs);
            }
            // The variants of a tagged union are visible where it is (spec 4.3.9).
            let of_variants = (!is_struct && !decl.raw).then_some(lower.db.def(def).vis);
            for (field, (name, ty)) in ast.list(decl.fields).iter().zip(lower.field_tys(decl.fields)) {
                out.fields.push(FieldTy {
                    name,
                    ty,
                    vis: of_variants.unwrap_or_else(|| lower.db.vis_in(field.vis, module)),
                    span: field.name.map_or(field.span, |name| name.span),
                });
            }
            out.backing = decl.backing.and_then(|expr| lower.backing(expr, is_struct));
            if !is_struct && !decl.raw {
                out.tags = lower.tags(decl.fields, out.backing);
            }
        }
        _ => {}
    }
    out.notes = lower.notes;
    out
}

pub(crate) fn trait_item(db: &mut Db, def: DefId) -> TraitItem {
    let Some((_, ItemKind::Trait(decl))) = db.decl(def) else { return TraitItem::default() };
    let mut lower = Lower::new(db, def, Unwritten::Error);
    let supers = decl.supers.and_then(|expr| lower.constraint(expr)).unwrap_or_default();
    TraitItem {
        supers: supers.traits,
        outlives: supers.outlives,
        is_unsafe: decl.is_unsafe,
        notes: lower.notes,
    }
}

pub(crate) fn impl_header(db: &mut Db, def: DefId) -> ImplHeader {
    let decl = match db.decl(def) {
        Some((_, ItemKind::Impl(decl))) => decl,
        _ => unreachable!("only an impl has a header"),
    };
    let mut lower = Lower::new(db, def, Unwritten::Fresh { param: OriginPart::HEADER, next: 0 });
    let self_ty = lower.ty(decl.self_ty);
    let trait_ref = decl.trait_ref.and_then(|expr| lower.trait_ref(expr));
    ImplHeader {
        self_ty,
        trait_ref,
        inherent: decl.trait_ref.is_none(),
        is_unsafe: decl.is_unsafe,
        notes: lower.notes,
    }
}

pub(crate) fn const_item(db: &mut Db, def: DefId) -> ConstItem {
    let (ty, value) = match db.decl(def) {
        Some((_, ItemKind::Const(decl))) => (decl.ty, decl.value),
        Some((_, ItemKind::Static(decl))) => (Some(decl.ty), None),
        Some((_, ItemKind::Comptime(_))) => {
            let ty = db.types.intern(TyKind::Void);
            let kind = ConstKind::Value { ty, value: None };
            return ConstItem { kind, ..ConstItem::default() };
        }
        _ => return ConstItem::default(),
    };
    let unwritten = match db.impl_or_trait(def) {
        Some(_) => Unwritten::Error,
        None => Unwritten::Static,
    };
    let mut lower = Lower::new(db, def, unwritten);
    let declared = ty.map(|ty| lower.param_kind(Some(ty)));
    // The `'static` that is left out is in the type of the constant, and none is in a type that
    // it is a name for.
    let in_name = match unwritten {
        Unwritten::Static => Unwritten::Field,
        other => other,
    };
    let kind = match declared {
        Some(ParamKind::Type(bounds)) => {
            lower.unwritten = in_name;
            let value = value.map(|value| lower.ty(value));
            ConstKind::Type { bounds, value }
        }
        // A build may give it another, which is looked for where code computes one.
        Some(ParamKind::Value(ty)) if lower.db.has_attr(def, "config") => ConstKind::Value { ty, value: None },
        Some(ParamKind::Value(ty)) => match value.map(|value| lower.known_value(value, ty)) {
            Some(Ok(value)) => ConstKind::Value { ty, value },
            Some(Err(reported)) => ConstKind::Failed(reported),
            None => ConstKind::Value { ty, value: None },
        },
        Some(ParamKind::Origin { .. }) => ConstKind::Inferred,
        None => match value {
            Some(value) if lower.is_type_expr(value) || lower.calls_type(value) => {
                lower.unwritten = in_name;
                ConstKind::Type {
                    bounds: Bounds::default(),
                    value: Some(lower.ty(value)),
                }
            }
            _ => ConstKind::Inferred,
        },
    };
    ConstItem { kind, notes: lower.notes }
}

/// The error for a declaration that depends on itself.
pub(crate) fn cycle(db: &mut Db, def: DefId) -> Reported {
    let data = *db.def(def);
    let name = data
        .name
        .map_or("this impl".to_string(), |name| format!("`{}`", db.text(name.name)));
    let span = db.def_span(def);
    db.late(Diagnostic::ty(data.file, span, TypeErrorKind::Cycle { name }))
}

/// The value of a constant, when it is known.
pub(crate) fn const_value(db: &mut Db, def: DefId) -> Option<(Value, TyId)> {
    match db.const_item(def).kind {
        ConstKind::Value { ty, value: Some(value) } => Some((db.types.value(value).clone(), ty)),
        _ => None,
    }
}
