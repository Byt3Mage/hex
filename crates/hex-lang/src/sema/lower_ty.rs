//! Turns types written in the source into `TyId`s. Types are ordinary
//! expressions in the AST (`&mut [T]`, `Grid(f32, 8)`, `type(Ord)`), so this
//! module walks an expression and builds the matching `TyKind`, using name
//! resolution to know what each name means.
//!
//! One `Lower` lowers the types of one definition: the names in an
//! expression are looked up in that definition's resolution. Errors are
//! collected in `diagnostics`; a type that cannot be lowered becomes the
//! error type, made from the proof that its error is reported
//! (`Types::error`), so one mistake gives one message.
//!
//! Besides types, this module lowers trait references (`Ord`,
//! `FromResidual(?never)`, `fn(int): bool` in a bound) and values used in
//! types (the `W * H` in `[T; W * H]`).

use crate::fx::HashMap;
use std::rc::Rc;

use super::{
    alias::Alias,
    comptime_form, display,
    errors::SemaErrorKind,
    items,
    poly::{Poly, PolyOp},
    predicates, sized,
    subst::Subst,
    traits,
    ty::{Arg, Field, GenericId, List, NotConcrete, Prim, TraitRef, TraitRefId, TyId, TyKind},
    values,
};
use crate::{
    comptime::{ConstError, InType, TypeValue, errors::ComptimeErrorKind},
    db::{Db, ParsedFile},
    diagnostics::{Diagnostic, Reported},
    layout,
    mir::instance::{ComptimeExpr, EnvId, Instance, InstanceId, Item, Part},
    resolve::{Builtin, DefId, DefKind, DefResolution, Res},
    source::FileId,
    syntax::{ast::*, span::Span, symbol::Symbol},
};

pub struct Lower<'db> {
    pub db: &'db mut Db,
    /// The definition whose resolution gives names their meaning.
    pub owner: DefId,
    file: FileId,
    parsed: Rc<ParsedFile>,
    pub(super) res: Rc<DefResolution>,
    pub diagnostics: Vec<Diagnostic>,
    /// True while lowering the header of the impl `owner`, where `Self` is
    /// what is being defined and so cannot be used.
    pub in_impl_header: bool,
    /// The type of each `@typeof(e)` in the type being lowered, filled in
    /// by the body checker, which alone can type `e`. Outside a body it is
    /// empty, and `@typeof` is an error.
    pub typeofs: HashMap<ExprId, TyId>,
    /// The type each part of the type being lowered computes at compile
    /// time, such as a `comptime for` item `T` or a field's `f.ty`, filled
    /// in by the body checker, which alone knows the items around it.
    /// Outside a body it is empty.
    pub type_values: HashMap<ExprId, TyId>,
    /// While `items::generics` lowers the owner's generic parameters, the
    /// bounds of those lowered so far, so a bound can name an earlier
    /// parameter's associated type, as `F` names `I::Item` in
    /// `impl<I: type(Iterator), F: type(Call(struct { I::Item }))>`.
    pub earlier: Option<Vec<List<TraitRefId>>>,
}

impl<'db> Lower<'db> {
    pub fn new(db: &'db mut Db, owner: DefId) -> Lower<'db> {
        let file = db.def(owner).file;
        let parsed = db.file_ast(file);
        let res = db.resolve_def(owner);
        Lower {
            db,
            owner,
            file,
            parsed,
            res,
            diagnostics: Vec::new(),
            in_impl_header: false,
            typeofs: HashMap::default(),
            type_values: HashMap::default(),
            earlier: None,
        }
    }

    /// The AST of the definition's file. Returned as an `Rc` so it can be
    /// read while `self` is borrowed mutably.
    pub fn ast(&self) -> Rc<ParsedFile> {
        self.parsed.clone()
    }

    pub fn error(&mut self, span: Span, kind: SemaErrorKind) -> Reported {
        self.db
            .report(&mut self.diagnostics, Diagnostic::sema(self.file, span, kind))
    }

    /// Reports `kind` at `expr`.
    pub(super) fn reject(&mut self, expr: ExprId, kind: SemaErrorKind) -> Reported {
        let span = self.parsed.ast[expr].span;
        self.error(span, kind)
    }

    /// Reports `kind` at `expr` and returns the error type.
    pub(super) fn fail(&mut self, expr: ExprId, kind: SemaErrorKind) -> TyId {
        let reported = self.reject(expr, kind);
        self.db.types.error(reported)
    }

    /// Keeps `diagnostic`, found by another query for the type being
    /// lowered, and gives the proof.
    fn keep(&mut self, diagnostic: Diagnostic) -> Reported {
        self.db.report(&mut self.diagnostics, diagnostic)
    }

    /// The proof for the error node the parser left at `expr`: the parser
    /// reports every one (or the lexer, for a token it could not read).
    pub(super) fn parse_error(&mut self, expr: ExprId) -> Reported {
        let span = self.parsed.ast[expr].span;
        self.parse_error_at(span)
    }

    /// The proof for what the parser found wrong at `span`.
    pub(super) fn parse_error_at(&mut self, span: Span) -> Reported {
        let at = Some((self.file, span));
        let parsed = self.parsed.clone();
        self.db.reported_among(
            &parsed.diagnostics,
            at,
            "the parser left an error node without reporting it",
        )
    }

    /// The proof for the name at `expr`, which name resolution left
    /// unresolved: it reports why.
    pub(super) fn unresolved(&mut self, expr: ExprId) -> Reported {
        let at = Some((self.file, self.parsed.ast[expr].span));
        let res = self.res.clone();
        self.db.reported_among(
            &res.diagnostics,
            at,
            "name resolution left a name unresolved without reporting it",
        )
    }

    /// The source text of `expr`, for messages.
    pub(super) fn text(&self, expr: ExprId) -> String {
        let span = self.parsed.ast[expr].span;
        self.db.sources.get(self.file).text[span.range()].to_string()
    }

    pub(super) fn intern(&mut self, kind: TyKind) -> TyId {
        self.db.types.intern(kind)
    }

    // ---------------------------------------------------------------------
    // Types

    /// A type in a place that holds its value, such as a parameter, a
    /// field or an array's element: it must have a size (`sema::sized`).
    /// An unsized type there, a library's resource type among them, is
    /// reported and becomes the error type.
    pub fn value_ty(&mut self, expr: ExprId) -> TyId {
        let ty = self.ty(expr);
        if layout::is_unsized(self.db, ty) || items::is_resource(self.db, ty) {
            let ty = display::show(self.db, ty);
            return self.fail(expr, SemaErrorKind::Unsized { ty });
        }
        ty
    }

    /// The type written as `expr`. A type nests as deep as a program
    /// writes it, so each level runs through `stack::deep`.
    pub fn ty(&mut self, expr: ExprId) -> TyId {
        crate::stack::deep(|| self.ty_kind(expr))
    }

    fn ty_kind(&mut self, expr: ExprId) -> TyId {
        if let Some(&ty) = self.type_values.get(&expr) {
            return ty;
        }
        let parsed = self.ast();
        match &parsed.ast[expr].kind {
            ExprKind::Paren(inner) => self.ty(*inner),
            ExprKind::Name(_) | ExprKind::SelfType => self.named(expr, &[]),
            ExprKind::Path { base, name } => self.path(expr, *base, *name),
            // Only a name can be applied to type arguments, as `List(int)`;
            // anything else in front of the parentheses names no type.
            ExprKind::Call { callee, inferred: None, args }
                if matches!(parsed.ast[*callee].kind, ExprKind::Name(_) | ExprKind::Path { .. }) =>
            {
                self.named(*callee, parsed.ast.list(*args))
            }
            ExprKind::Unary { op, operand } => {
                let make: fn(TyId) -> TyKind = match op {
                    UnOp::Ref => |to| TyKind::Ref { mutable: false, to },
                    UnOp::RefMut => |to| TyKind::Ref { mutable: true, to },
                    UnOp::RawPtr => TyKind::Raw,
                    UnOp::Optional => TyKind::Optional,
                    _ => return self.not_a_type(expr),
                };
                // A reference may point at an unsized type; an optional
                // holds its value.
                let inner = match op {
                    UnOp::Optional => self.value_ty(*operand),
                    _ => self.ty(*operand),
                };
                if self.db.types.is_error(inner) {
                    return inner;
                }
                self.intern(make(inner))
            }
            ExprKind::Array(elems) if elems.len() == 1 => {
                let elem = self.value_ty(parsed.ast.list(*elems)[0]);
                if self.db.types.is_error(elem) {
                    return elem;
                }
                self.intern(TyKind::Slice(elem))
            }
            ExprKind::ArrayRepeat { elem, len: written } => {
                let elem = self.value_ty(*elem);
                if self.db.types.is_error(elem) {
                    return elem;
                }
                let len = match self.value(*written) {
                    Ok(len) => len,
                    Err(reported) => return self.db.types.error(reported),
                };
                if let Some(value) = len.as_constant()
                    && !values::LENGTH.holds(value)
                {
                    return self.fail(*written, SemaErrorKind::NegativeLength { value });
                }
                let len = self.db.types.intern_poly(len);
                self.intern(TyKind::Array(elem, len))
            }
            ExprKind::FnType { params, ret } => {
                let params: Vec<TyId> = parsed.ast.list(*params).iter().map(|&p| self.value_ty(p)).collect();
                let params = self.db.types.intern_list(&params);
                let ret = match ret {
                    Some(ret) => self.value_ty(*ret),
                    None => self.db.types.prim(Prim::Void),
                };
                self.intern(TyKind::Fn { params, ret })
            }
            ExprKind::StructType { fields } => self.record(parsed.ast.list(*fields), false),
            ExprKind::UnionType { fields } => self.record(parsed.ast.list(*fields), true),
            ExprKind::EnumType { backing, variants } => {
                let (backing, variants) = self.enum_parts(*backing, parsed.ast.list(*variants));
                let variants = self.db.types.intern_list(&variants);
                self.intern(TyKind::Enum { backing, variants })
            }
            ExprKind::TypeType { bounds } => {
                let bounds = self.bounds(parsed.ast.list_or_empty(*bounds));
                let bounds: Vec<_> = bounds.into_iter().map(|b| self.db.types.intern_trait_ref(b)).collect();
                let bounds = self.db.types.intern_list(&bounds);
                self.intern(TyKind::Type(bounds))
            }
            ExprKind::Builtin { name, .. } if self.db.name(name.name) == "typeof" => match self.typeofs.get(&expr) {
                Some(&ty) => ty,
                None => self.fail(expr, SemaErrorKind::TypeOfOutsideBody),
            },
            ExprKind::Error => {
                let reported = self.parse_error(expr);
                self.db.types.error(reported)
            }
            _ => self.not_a_type(expr),
        }
    }

    fn not_a_type(&mut self, expr: ExprId) -> TyId {
        let what = self.text(expr);
        self.fail(expr, SemaErrorKind::NotAType { what })
    }

    /// A name used as a type, possibly applied to arguments: `int`, `T`,
    /// `Self`, `List(int)`, `any(Draw)`.
    fn named(&mut self, name: ExprId, args: &[ExprId]) -> TyId {
        let Some(&res) = self.res.names.get(&name) else {
            // A path through a type, such as `String::new`, is left to the
            // type checker, so name resolution reported nothing; applied to
            // arguments in a type, it names no type. Other unresolved names
            // were already reported by name resolution.
            let parsed = self.ast();
            if let ExprKind::Path { base, .. } = parsed.ast[name].kind
                && self.res.names.contains_key(&base)
            {
                return self.not_a_type(name);
            }
            let reported = self.unresolved(name);
            return self.db.types.error(reported);
        };
        if let Res::Builtin(Builtin::Any) = res {
            let traits = self.bounds(args);
            let traits = super::traits::object_traits(self.db, traits);
            return self.intern(TyKind::Any(traits));
        }
        if let Res::Def(def) = res
            && matches!(self.db.def(def).kind, DefKind::Struct | DefKind::Union | DefKind::Enum)
        {
            let args = match self.args(name, def, args) {
                Ok(args) => args,
                Err(reported) => return self.db.types.error(reported),
            };
            let at = (self.file, self.parsed.ast[name].span);
            if let Some(failed) = predicates::check(self.db, def, args, Some(at)) {
                let _ = self.keep(failed);
            }
            let ty = self.intern(TyKind::Named { def, args });
            return self.sized_args(name, ty, args);
        }
        if let Res::Def(def) = res
            && self.db.def(def).kind == DefKind::Fn
        {
            return self.type_call(name, def, args);
        }
        if let Res::Def(def) = res
            && self.db.def(def).kind == DefKind::Const
            && !self.db.generics(def).params.is_empty()
        {
            return self.const_call(name, def, args);
        }
        // A trait is not a type, with arguments or without; its count of
        // arguments says nothing.
        if let Res::Def(def) = res
            && self.db.def(def).kind == DefKind::Trait
        {
            return self.not_a_type(name);
        }
        if !args.is_empty() {
            let name_text = self.text(name);
            return self.fail(
                name,
                SemaErrorKind::WrongArgCount { name: name_text, expected: 0, found: args.len() },
            );
        }
        match res {
            Res::Builtin(builtin) => match builtin_prim(builtin) {
                Some(prim) => self.db.types.prim(prim),
                None => self.not_a_type(name),
            },
            Res::Generic { owner, index } => {
                let param = GenericId { owner, index };
                if items::param_is_type(self.db, param) {
                    self.intern(TyKind::Param(param))
                } else {
                    self.not_a_type(name)
                }
            }
            Res::SelfType(owner) => self.self_ty(name, owner),
            Res::Def(def) if self.db.def(def).kind == DefKind::Const => self.type_const(name, def),
            Res::Def(_) | Res::Local(_) => self.not_a_type(name),
        }
    }

    /// `ty`, a named type applied to `args`, unless an unsized argument
    /// makes it hold an unsized value, as `List(str)` does; that is
    /// reported, and the type is an error.
    fn sized_args(&mut self, at: ExprId, ty: TyId, args: List<Arg>) -> TyId {
        let unsized_arg = (0..args.len()).any(|i| match self.db.types.at(args, i) {
            Arg::Ty(arg) => layout::is_unsized(self.db, arg) || sized::unsized_part(self.db, arg).is_some(),
            Arg::Value(_) => false,
        });
        if !unsized_arg {
            return ty;
        }
        match sized::unsized_part(self.db, ty) {
            Some(part) => {
                let (ty, part) = (display::show(self.db, ty), display::show(self.db, part));
                self.fail(at, SemaErrorKind::HoldsUnsized { ty, part })
            }
            None => ty,
        }
    }

    /// `F(args)` where `F` is a type function, a function that returns
    /// `type` and takes only comptime parameters: it is run at compile time
    /// with `args`, and its result is the type.
    fn type_call(&mut self, name: ExprId, def: DefId, args: &[ExprId]) -> TyId {
        let sig = self.db.fn_sig(def);
        let generics = self.db.generics(def);
        let returns_type = matches!(self.db.types.kind(sig.ret), TyKind::Type(_));
        let all_comptime = generics.params.iter().all(|param| param.position.is_some());
        if !returns_type || !sig.params.is_empty() || !all_comptime || items::generic_parent(self.db, def).is_some() {
            return self.not_a_type(name);
        }
        if generics.params.len() != args.len() {
            let name_text = self.text(name);
            let (expected, found) = (generics.params.len(), args.len());
            return self.fail(name, SemaErrorKind::WrongArgCount { name: name_text, expected, found });
        }
        let mut lowered = Vec::with_capacity(args.len());
        for (param, &arg) in generics.params.iter().zip(args) {
            let arg = match param.is_type(self.db) {
                true => Arg::Ty(self.ty(arg)),
                false => match self.value_of(arg, Some(param.ty)) {
                    Ok(value) => Arg::Value(self.db.types.intern_poly(value)),
                    Err(reported) => return self.db.types.error(reported),
                },
            };
            lowered.push(arg);
        }
        let args = self.db.types.intern_list(&lowered);
        match Instance::new(self.db, Item::Def(def), args) {
            Ok(instance) => {
                let id = self.db.instances.intern(instance);
                self.computed_type(name, id)
            }
            // Arguments that depend on generic parameters have no values
            // yet: the call is kept, and runs once a substitution gives
            // them.
            Err(NotConcrete::Open) => self.intern(TyKind::Call { def, args }),
            Err(NotConcrete::Erroneous(reported)) => self.db.types.error(reported),
        }
    }

    /// `C(args)`, a constant with parameters used as a type (spec 7.6). A
    /// transparent one is its value with `args` put in, in generic code
    /// too. A computed one runs at compile time once no argument depends on
    /// a generic parameter, and until then is a `TyKind::Call`, known by
    /// its declared bound.
    fn const_call(&mut self, name: ExprId, def: DefId, args: &[ExprId]) -> TyId {
        let is_type = self
            .db
            .const_type(def)
            .is_some_and(|ty| matches!(self.db.types.kind(ty), TyKind::Type(_)));
        if !is_type {
            return self.not_a_type(name);
        }
        let args = match self.args(name, def, args) {
            Ok(args) => args,
            Err(reported) => return self.db.types.error(reported),
        };
        // The instance, once no argument depends on a generic parameter.
        let instance = match Instance::new(self.db, Item::Def(def), args) {
            Ok(instance) => Some(instance),
            Err(NotConcrete::Open) => None,
            Err(NotConcrete::Erroneous(reported)) => return self.db.types.error(reported),
        };
        if instance.is_some() {
            self.const_bounds(name, def, args);
        }
        match (self.db.alias(def), instance) {
            (Some(Alias::Transparent(value)), _) => Subst::of_params(&self.db.types, def, args).ty(self.db, value),
            (Some(Alias::Computed), None) => self.intern(TyKind::Call { def, args }),
            (Some(Alias::Computed), Some(instance)) => {
                let id = self.db.instances.intern(instance);
                self.computed_type(name, id)
            }
            // Asked while working out whether `def` is transparent, as when
            // its own type uses it.
            (None, _) => {
                let name_text = self.text(name);
                self.fail(name, SemaErrorKind::CyclicConstant { name: name_text })
            }
        }
    }

    /// Reports each bound on the parameters of the constant `def` that its
    /// concrete arguments `args` do not satisfy.
    fn const_bounds(&mut self, at: ExprId, def: DefId, args: List<Arg>) {
        let subst = Subst::of_params(&self.db.types, def, args);
        let generics = self.db.generics(def);
        for (index, param) in generics.params.iter().enumerate() {
            let Some(bounds) = param.bounds(self.db) else { continue };
            let param_ty = self.intern(TyKind::Param(GenericId { owner: def, index: index as u32 }));
            let ty = subst.ty(self.db, param_ty);
            for i in 0..bounds.len() {
                let bound = self.db.types.trait_ref(self.db.types.at(bounds, i));
                let bound = subst.trait_ref(self.db, bound);
                if traits::satisfies(self.db, bound, ty) == Some(false) {
                    let (ty, bound) = (display::show(self.db, ty), display::show_trait(self.db, bound));
                    let _ = self.reject(at, SemaErrorKind::Unsatisfied { ty, bound });
                }
            }
        }
    }

    /// A constant of type `type` used as a type.
    fn type_const(&mut self, name: ExprId, def: DefId) -> TyId {
        let is_type = self
            .db
            .const_type(def)
            .is_some_and(|ty| matches!(self.db.types.kind(ty), TyKind::Type(_)));
        if !is_type {
            return self.not_a_type(name);
        }
        if !items::identity_args(self.db, def).is_empty() {
            let reported = self.missing_args(name, def);
            return self.db.types.error(reported);
        }
        let id = self.db.instances.intern(Instance::plain(def));
        self.computed_type(name, id)
    }

    /// The type the instance `id` computes, for the type written at `at`.
    fn computed_type(&mut self, at: ExprId, id: InstanceId) -> TyId {
        let reported = match self.db.type_value(id) {
            TypeValue::Type(ty) => return ty,
            TypeValue::Failed(diagnostic) => self.keep(diagnostic),
            TypeValue::Reported(reported) => reported,
            TypeValue::Cycle => {
                let span = self.ast().ast[at].span;
                self.keep(Diagnostic::comptime(self.file, span, ComptimeErrorKind::ConstCycle))
            }
        };
        self.db.types.error(reported)
    }

    /// The arguments of the named type or trait `def`, checked against its
    /// generic parameters. The proof of the first error otherwise: a wrong
    /// number of them, or a value argument with no value. Every argument
    /// is lowered either way, so each mistake is reported.
    fn args(&mut self, at: ExprId, def: DefId, args: &[ExprId]) -> Result<List<Arg>, Reported> {
        let generics = self.db.generics(def);
        if generics.params.len() != args.len() {
            let name = self.text(at);
            let (expected, found) = (generics.params.len(), args.len());
            return Err(self.reject(at, SemaErrorKind::WrongArgCount { name, expected, found }));
        }
        let mut failed = None;
        // Lowering an argument may build lists of its own, which the
        // scratch stack nests, so the list is finished whatever happens.
        let mark = self.db.types.begin();
        for (param, &arg) in generics.params.iter().zip(args) {
            let arg = match param.is_type(self.db) {
                true => Arg::Ty(self.ty(arg)),
                false => match self.value_of(arg, Some(param.ty)) {
                    Ok(value) => Arg::Value(self.db.types.intern_poly(value)),
                    Err(reported) => {
                        failed = failed.or(Some(reported));
                        continue;
                    }
                },
            };
            self.db.types.push(arg);
        }
        let list = self.db.types.finish(mark);
        match failed {
            Some(reported) => Err(reported),
            None => Ok(list),
        }
    }

    /// `Self` inside the struct, union, enum, trait or impl `owner`.
    fn self_ty(&mut self, at: ExprId, owner: DefId) -> TyId {
        match self.db.def(owner).kind {
            DefKind::Trait => self.intern(TyKind::Param(GenericId { owner, index: GenericId::SELF })),
            DefKind::Impl if self.in_impl_header && owner == self.owner => {
                self.fail(at, SemaErrorKind::SelfInImplHeader)
            }
            DefKind::Impl => self.db.impl_header(owner).self_ty,
            _ => {
                let args = items::own_args(self.db, owner);
                let args = self.db.types.intern_list(&args);
                self.intern(TyKind::Named { def: owner, args })
            }
        }
    }

    /// `base::name` used as a type: a type reached through modules, or an
    /// associated type.
    fn path(&mut self, expr: ExprId, base: ExprId, name: Ident) -> TyId {
        if self.res.names.contains_key(&expr) {
            return self.named(expr, &[]);
        }
        // `Self::Output` inside a trait impl is that impl's own definition.
        if let Some(&Res::SelfType(owner)) = self.res.names.get(&base)
            && self.db.def(owner).kind == DefKind::Impl
            && let Some(item) = items::child_named(self.db, owner, name.name, DefKind::Const)
        {
            return items::assoc_value(self.db, item);
        }
        self.assoc_path(expr, base, name)
    }

    /// An anonymous `struct { ... }` or `union { ... }`. A union field with
    /// no type has type `void`.
    fn record(&mut self, decls: &[FieldDecl], union: bool) -> TyId {
        let fields = self.fields(decls);
        let fields = self.db.types.intern_list(&fields);
        self.intern(TyKind::Record { union, fields })
    }

    /// The fields of a struct or union, named or positional, with duplicate
    /// names reported.
    pub fn fields(&mut self, decls: &[FieldDecl]) -> Vec<(Field, TyId)> {
        let mut fields: Vec<(Field, TyId)> = Vec::with_capacity(decls.len());
        for (index, decl) in decls.iter().enumerate() {
            let field = match decl.name {
                Some(name) => Field::Named(name.name),
                None => Field::Index(index as u32),
            };
            // Positional fields are numbered, so only names repeat.
            if let Field::Named(name) = field
                && fields.iter().any(|(f, _)| *f == field)
            {
                let name = self.db.name(name).to_string();
                let _ = self.error(decl.span, SemaErrorKind::Duplicate { name });
            }
            let ty = match decl.ty {
                Some(ty) => self.value_ty(ty),
                None => self.db.types.prim(Prim::Void),
            };
            fields.push((field, ty));
        }
        fields
    }

    /// The backing type and variant values of an enum. The backing type
    /// defaults to `int`; a variant without `= value` takes the previous
    /// value plus one, starting at zero.
    pub fn enum_parts(&mut self, backing: Option<ExprId>, variants: &[Variant]) -> (TyId, Vec<(Symbol, i128)>) {
        let backing_ty = match backing {
            Some(expr) => {
                let ty = self.ty(expr);
                let is_int = matches!(self.db.types.kind(ty), TyKind::Prim(p) if p.is_int());
                if !is_int && !self.db.types.is_error(ty) {
                    let _ = self.reject(expr, SemaErrorKind::BadEnumBacking);
                }
                ty
            }
            None => self.db.types.prim(Prim::I64),
        };
        // A backing type that is not an integer type is reported; its
        // variants are numbered all the same, and nothing checks them.
        let backing_class = match values::class(self.db, backing_ty) {
            class @ values::Class::Int { .. } => Some(class),
            _ => None,
        };
        let mut out: Vec<(Symbol, i128)> = Vec::with_capacity(variants.len());
        // The value of a variant written without one; `None` after a
        // variant whose value is not known, which is reported.
        let mut next: Option<i128> = Some(0);
        for variant in variants {
            if out.iter().any(|(name, _)| *name == variant.name.name) {
                let name = self.db.name(variant.name.name).to_string();
                let _ = self.error(variant.name.span, SemaErrorKind::Duplicate { name });
            }
            // Typed as the backing type, and checked against it below, so a
            // value out of its range keeps its variant.
            let value = match variant.value {
                None => next,
                Some(expr) => match self
                    .value_parts(expr, backing_class.as_ref().map(|_| backing_ty))
                    .map(|v| v.as_constant())
                {
                    Ok(Some(value)) => Some(value),
                    // An enum is never generic, and is not declared inside
                    // a generic function, so its values mention no
                    // parameter.
                    Ok(None) => {
                        let span = self.parsed.ast[expr].span;
                        let what = "an enum variant's value depends on a generic parameter";
                        let _ = self
                            .db
                            .internal_error(Diagnostic::internal(Some((self.file, span)), what));
                        None
                    }
                    Err(_) => None,
                },
            };
            // Each variant's value is a value of the backing type (spec
            // 5.3.2), reported where it is written, or at the variant for
            // one after the last.
            let value = match value {
                Some(value) if backing_class.as_ref().is_none_or(|class| class.holds(value)) => value,
                // Reported, which fails the compile; the variant keeps the
                // value, so its uses are not reported again.
                Some(value) => {
                    let ty = display::show(self.db, backing_ty);
                    let kind = SemaErrorKind::NotAValueOf { value: value.to_string(), ty };
                    let span = variant.value.map_or(variant.span, |expr| self.parsed.ast[expr].span);
                    let _ = self.error(span, kind);
                    value
                }
                // Reported, which fails the compile; the variant takes no
                // value, so one mistake gives one message.
                None => {
                    next = None;
                    continue;
                }
            };
            if out.iter().any(|(_, v)| *v == value) {
                let _ = self.error(variant.span, SemaErrorKind::DuplicateVariantValue { value });
            }
            out.push((variant.name.name, value));
            next = value.checked_add(1);
        }
        (backing_ty, out)
    }

    // ---------------------------------------------------------------------
    // Values in types

    /// A value used in a type: an array length or a value argument. These
    /// are integer arithmetic over literals, constants, value parameters
    /// and plain enum variants. Constants are computed at compile time;
    /// sums and products are polynomials, and the other operations opaque
    /// terms. Anything else needs compile-time evaluation of an
    /// expression. The error is the proof that why it has none is reported.
    /// A value in a type that is not integer arithmetic, such as `s.n` or
    /// a struct literal given to a type function: the expression computed
    /// on its own at compile time, as `ty` when that is known. One that
    /// depends on generic parameters is a term computed for each instance
    /// (see `poly`).
    fn computed(&mut self, expr: ExprId, ty: Option<TyId>) -> Result<Poly, Reported> {
        // A value of a type with an error has nothing to be computed as.
        if let Some(reported) = ty.and_then(|ty| Reported::carried(&self.db.types, ty)) {
            return Err(reported);
        }
        let declared = ty.filter(|&ty| !self.db.types.mentions_params(ty));
        let key = ComptimeExpr {
            owner: self.owner,
            expr,
            ty: declared,
            env: EnvId::EMPTY,
            part: Part::Whole,
        };
        let typed = self.db.typed_comptime(key);
        let mut failed = None;
        for diagnostic in typed.diagnostics.iter() {
            failed = Some(self.keep(diagnostic.clone()));
        }
        if let Some(reported) = failed.or_else(|| typed.error_node()) {
            return Err(reported);
        }
        let args = items::identity_args(self.db, self.owner);
        let args = self.db.types.intern_list(&args);
        if !crate::mir::instance::is_closed(self.db, key) {
            return Ok(Poly::comptime(comptime_form::term(self.db, key, args)));
        }
        match crate::comptime::evaluate(self.db, Item::Comptime(key), args)
            .as_ref()
            .clone()
        {
            Ok(value) => Ok(self.db.as_argument(value)),
            Err(ConstError::Error(diagnostic)) => Err(self.keep(diagnostic)),
            Err(ConstError::Cycle) => {
                let span = self.ast().ast[expr].span;
                Err(self.keep(Diagnostic::comptime(self.file, span, ComptimeErrorKind::ConstCycle)))
            }
            Err(ConstError::Reported(reported)) => Err(reported),
        }
    }

    /// The value of the constant `def`, named by `expr` inside a type
    /// where a value of type `ty` is expected.
    /// It is computed at compile time; see `comptime::const_in_type`.
    fn constant(&mut self, expr: ExprId, def: DefId, ty: Option<TyId>) -> Result<Poly, Reported> {
        match self.db.const_in_type(def) {
            InType::Value(value) => {
                if let Some(declared) = self.db.const_type(def) {
                    self.value_kind(expr, declared, ty)?;
                }
                Ok(Poly::constant(value))
            }
            InType::Failed(reported) => Err(reported),
            InType::Cycle => {
                let span = self.ast().ast[expr].span;
                Err(self.keep(Diagnostic::comptime(self.file, span, ComptimeErrorKind::ConstCycle)))
            }
            InType::NotScalar => {
                let what = self.text(expr);
                Err(self.reject(expr, SemaErrorKind::NotAValue { what }))
            }
            InType::Generic => Err(self.missing_args(expr, def)),
        }
    }

    /// Reports the constant with parameters `def`, named by `expr` without
    /// its arguments, as `Z` for `const Z(T: type)`. A name reaches its
    /// constant only when the constant is not inside a generic impl or
    /// trait, so the parameters it lacks are its own.
    fn missing_args(&mut self, expr: ExprId, def: DefId) -> Reported {
        let name = self.text(expr);
        let expected = self.db.generics(def).params.len();
        self.reject(expr, SemaErrorKind::WrongArgCount { name, expected, found: 0 })
    }

    /// A value whose type is `int`, as an array's length.
    pub fn value(&mut self, expr: ExprId) -> Result<Poly, Reported> {
        let int = self.db.types.prim(Prim::I64);
        self.value_of(expr, Some(int))
    }

    /// `value` for a value whose type is `ty`, when it is known: a value
    /// of that type (spec 5.4.5). Its parts must be values of the type's
    /// kind, and a value known now must be one of the type's values. Every
    /// integer type stands for every other here, and the range is what is
    /// checked, so `[T; N]` takes an `N: u8`.
    pub fn value_of(&mut self, expr: ExprId, ty: Option<TyId>) -> Result<Poly, Reported> {
        let ty = ty.filter(|&ty| !self.db.types.mentions_params(ty));
        let value = self.value_parts(expr, ty)?;
        if let (Some(ty), Some(value)) = (ty, value.as_constant())
            && let Some((value, ty)) = values::mismatch(self.db, value, ty)
        {
            return Err(self.reject(expr, SemaErrorKind::NotAValueOf { value, ty }));
        }
        Ok(value)
    }

    /// Checks that a part of type `found`, written as `expr`, may stand in
    /// a value of type `ty`: the same type, or two integer types.
    fn value_kind(&mut self, expr: ExprId, found: TyId, ty: Option<TyId>) -> Result<(), Reported> {
        let Some(ty) = ty else { return Ok(()) };
        if (found == ty) || self.db.types.is_error(found) || self.db.types.is_error(ty) {
            return Ok(());
        }
        let ints = (values::class(self.db, found), values::class(self.db, ty));
        if let (values::Class::Int { .. }, values::Class::Int { .. }) = ints {
            return Ok(());
        }
        let (expected, found) = (display::show(self.db, ty), display::show(self.db, found));
        Err(self.reject(expr, SemaErrorKind::Mismatch { expected, found }))
    }

    /// The value written as `expr`, of kind `ty` when given; see
    /// `value_of`.
    fn value_parts(&mut self, expr: ExprId, ty: Option<TyId>) -> Result<Poly, Reported> {
        crate::stack::deep(|| {
            let parsed = self.ast();
            let kind = &parsed.ast[expr].kind;
            let int = self.db.types.prim(Prim::I64);
            // Each arm gives the value, or `None` when it overflows.
            let value = match kind {
                ExprKind::Paren(inner) => return self.value_parts(*inner, ty),
                ExprKind::Lit(Lit::Int(value)) => {
                    self.value_kind(expr, int, ty)?;
                    Some(Poly::constant(i128::from(*value)))
                }
                ExprKind::Lit(Lit::Bool(value)) => {
                    let bool_ty = self.db.types.prim(Prim::Bool);
                    self.value_kind(expr, bool_ty, ty)?;
                    Some(Poly::constant(i128::from(*value)))
                }
                ExprKind::Lit(Lit::Char(value)) => {
                    let char_ty = self.db.types.prim(Prim::Char);
                    self.value_kind(expr, char_ty, ty)?;
                    Some(Poly::constant(i128::from(u32::from(*value))))
                }
                // Arithmetic is on integers: its operands are of the integer
                // type the result is, or `int`.
                ExprKind::Unary { op: UnOp::Neg, operand } => {
                    self.value_kind(expr, int, ty)?;
                    Poly::constant(0).sub(&self.value_parts(*operand, Some(ty.unwrap_or(int)))?)
                }
                ExprKind::Binary { op, lhs, rhs } if let Some(op) = arith(*op) => {
                    self.value_kind(expr, int, ty)?;
                    let operand_ty = Some(ty.unwrap_or(int));
                    let (lhs, rhs) = (self.value_parts(*lhs, operand_ty)?, self.value_parts(*rhs, operand_ty)?);
                    let at = (self.file, parsed.ast[expr].span);
                    match arithmetic(op, &lhs, &rhs, at, || self.text(expr)) {
                        Ok(value) => Some(value),
                        Err(kind) => return Err(self.reject(expr, kind)),
                    }
                }
                ExprKind::Name(_) => match self.res.names.get(&expr) {
                    Some(&Res::Generic { owner, index })
                        if !items::param_is_type(self.db, GenericId { owner, index }) =>
                    {
                        let param = GenericId { owner, index };
                        if let Some(declared) = items::param_type(self.db, param) {
                            self.value_kind(expr, declared, ty)?;
                        }
                        Some(Poly::param(param))
                    }
                    None => return Err(self.unresolved(expr)),
                    Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Const => {
                        return self.constant(expr, def, ty);
                    }
                    Some(Res::Local(_)) => {
                        let what = self.text(expr);
                        return Err(self.reject(expr, SemaErrorKind::LocalInType { what }));
                    }
                    Some(_) => {
                        let what = self.text(expr);
                        return Err(self.reject(expr, SemaErrorKind::NotAValue { what }));
                    }
                },
                ExprKind::Path { base, name } => match self.res.names.get(&expr) {
                    Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Const => {
                        return self.constant(expr, def, ty);
                    }
                    _ => match self.res.names.get(base) {
                        Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Enum => {
                            let enum_ty = self.intern(TyKind::Named { def, args: List::EMPTY });
                            self.value_kind(expr, enum_ty, ty)?;
                            match items::variant_value(self.db, def, name.name) {
                                Some(value) => Some(Poly::constant(value)),
                                None => {
                                    let what = self.text(expr);
                                    return Err(self.reject(expr, SemaErrorKind::NotAValue { what }));
                                }
                            }
                        }
                        _ => return self.computed(expr, ty),
                    },
                },
                ExprKind::Error => return Err(self.parse_error(expr)),
                _ => return self.computed(expr, ty),
            };
            match value {
                Some(value) => Ok(value),
                None => Err(self.reject(expr, SemaErrorKind::ValueOverflow)),
            }
        })
    }

    // ---------------------------------------------------------------------
    // Traits

    /// The traits listed in `type(...)` or `any(...)`. One that is not a
    /// trait is reported and left out.
    pub fn bounds(&mut self, exprs: &[ExprId]) -> Vec<TraitRef> {
        let mut out = Vec::new();
        for &expr in exprs {
            match self.constraint_const(expr) {
                Some(Ok(traits)) => out.extend(traits),
                // Reported, or the error of a constant already reported.
                Some(Err(_)) => {}
                None => out.extend(self.trait_ref(expr).ok()),
            }
        }
        out
    }

    /// The traits of a constant written among bounds whose value is a set
    /// of them, a `type(…)` (spec 7.6.8): with `const Pack: type =
    /// type(Draw, Debug);`, `any(Pack)` is `any(Draw, Debug)`, and
    /// `type(Pack, Eq)` is `type(Draw, Debug, Eq)`. `None` when `expr` does
    /// not name a constant, so it is read as a trait.
    fn constraint_const(&mut self, expr: ExprId) -> Option<Result<Vec<TraitRef>, Reported>> {
        let parsed = self.ast();
        let name = match &parsed.ast[expr].kind {
            ExprKind::Paren(inner) => return self.constraint_const(*inner),
            ExprKind::Name(_) | ExprKind::Path { .. } => expr,
            ExprKind::Call { callee, inferred: None, .. } => *callee,
            _ => return None,
        };
        let def = match self.res.names.get(&name) {
            Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Const => def,
            _ => return None,
        };
        // A constant whose value is no type, as `const N: int = 3;`, names
        // no trait either.
        let holds_types = self
            .db
            .const_type(def)
            .is_some_and(|ty| matches!(self.db.types.kind(ty), TyKind::Type(_)));
        if !holds_types {
            let what = self.text(expr);
            return Some(Err(self.reject(expr, SemaErrorKind::NotATrait { what })));
        }
        let ty = self.ty(expr);
        Some(match self.db.types.kind(ty) {
            TyKind::Type(traits) => {
                let ids = self.db.types.list(traits).to_vec();
                Ok(ids.into_iter().map(|id| self.db.types.trait_ref(id)).collect())
            }
            TyKind::Error(reported) => Err(reported),
            _ => {
                let what = self.text(expr);
                Err(self.reject(expr, SemaErrorKind::NotATrait { what }))
            }
        })
    }

    /// A trait, possibly applied to arguments, or the function-type sugar
    /// `fn(A, B): R` for `Call(struct { A, B })` with `Output = R`.
    pub fn trait_ref(&mut self, expr: ExprId) -> Result<TraitRef, Reported> {
        crate::stack::deep(|| {
            let parsed = self.ast();
            let (name, args): (ExprId, &[ExprId]) = match &parsed.ast[expr].kind {
                ExprKind::Paren(inner) => return self.trait_ref(*inner),
                ExprKind::FnType { params, ret } => return Ok(self.call_sugar(parsed.ast.list(*params), *ret)),
                ExprKind::Call { callee, inferred: None, args } => (*callee, parsed.ast.list(*args)),
                ExprKind::Name(_) | ExprKind::Path { .. } => (expr, &[]),
                ExprKind::Error => return Err(self.parse_error(expr)),
                _ => {
                    let what = self.text(expr);
                    return Err(self.reject(expr, SemaErrorKind::NotATrait { what }));
                }
            };
            match self.res.names.get(&name) {
                Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Trait => {
                    let args = self.args(name, def, args)?;
                    Ok(TraitRef { def, args, assoc: List::EMPTY })
                }
                None => Err(self.unresolved(name)),
                Some(_) => {
                    let what = self.text(name);
                    Err(self.reject(name, SemaErrorKind::NotATrait { what }))
                }
            }
        })
    }

    fn call_sugar(&mut self, params: &[ExprId], ret: Option<ExprId>) -> TraitRef {
        let (call, output) = (self.db.lang.call.def, self.db.lang.call.output);
        let fields: Vec<(Field, TyId)> = params
            .iter()
            .enumerate()
            .map(|(i, &p)| (Field::Index(i as u32), self.ty(p)))
            .collect();
        let fields = self.db.types.intern_list(&fields);
        let args = self.intern(TyKind::Record { union: false, fields });
        let ret = match ret {
            Some(ret) => self.ty(ret),
            None => self.db.types.prim(Prim::Void),
        };
        TraitRef {
            def: call,
            args: self.db.types.intern_list(&[Arg::Ty(args)]),
            assoc: self.db.types.intern_list(&[(output, ret)]),
        }
    }
}

/// The primitive a built-in type name stands for. `any` is not a primitive
/// and is handled where it is applied to its traits.
fn builtin_prim(builtin: Builtin) -> Option<Prim> {
    Some(match builtin {
        Builtin::Bool => Prim::Bool,
        Builtin::Char => Prim::Char,
        Builtin::Void => Prim::Void,
        Builtin::Never => Prim::Never,
        Builtin::I8 => Prim::I8,
        Builtin::I16 => Prim::I16,
        Builtin::I32 => Prim::I32,
        Builtin::I64 | Builtin::Int => Prim::I64,
        Builtin::U8 => Prim::U8,
        Builtin::U16 => Prim::U16,
        Builtin::U32 => Prim::U32,
        Builtin::U64 | Builtin::Uint => Prim::U64,
        Builtin::F32 => Prim::F32,
        Builtin::F64 | Builtin::Float => Prim::F64,
        Builtin::Str => Prim::Str,
        Builtin::Module => Prim::Module,
        Builtin::Any => return None,
    })
}

/// An operation a value in a type may use: a sum, difference or product,
/// kept as a polynomial, or another integer operation, kept as an opaque
/// term over parameters (see `poly`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Arith {
    Add,
    Sub,
    Mul,
    Op(PolyOp),
}

/// The operation the binary operator `op` is in a value in a type, or
/// `None` when a value in a type may not use it.
pub(crate) fn arith(op: BinOp) -> Option<Arith> {
    match op {
        BinOp::Add => Some(Arith::Add),
        BinOp::Sub => Some(Arith::Sub),
        BinOp::Mul => Some(Arith::Mul),
        _ => poly_op(op).map(Arith::Op),
    }
}

/// `lhs op rhs`, written at `at` as the text `what` gives: a sum,
/// difference or product of polynomials, or another operation, computed
/// on constants and kept as an opaque term over parameters (see `poly`).
/// Values in types and integer comptime arguments are both lowered with
/// it, so one value is one polynomial wherever it is written. The error
/// when it overflows, or when an operation on two constants fails, which
/// names their values.
pub(crate) fn arithmetic(
    op: Arith,
    lhs: &Poly,
    rhs: &Poly,
    at: (FileId, Span),
    what: impl FnOnce() -> String,
) -> Result<Poly, SemaErrorKind> {
    let computed = match op {
        Arith::Add => lhs.add(rhs),
        Arith::Sub => lhs.sub(rhs),
        Arith::Mul => lhs.mul(rhs),
        Arith::Op(op) => {
            let computed = Poly::op_at(op, lhs, rhs, Some(at));
            if let (None, Some(a), Some(b)) = (&computed, lhs.as_constant(), rhs.as_constant()) {
                let computed = format!("{a} {} {b}", op.symbol());
                return Err(SemaErrorKind::ValueFailed { what: what(), computed, reason: op.failure() });
            }
            computed
        }
    };
    computed.ok_or(SemaErrorKind::ValueOverflow)
}

/// The opaque-term operation of a binary operator, for the operators a
/// value in a type may use beyond `+`, `-` and `*`.
fn poly_op(op: BinOp) -> Option<PolyOp> {
    Some(match op {
        BinOp::Div => PolyOp::Div,
        BinOp::Rem => PolyOp::Rem,
        BinOp::Shl => PolyOp::Shl,
        BinOp::Shr => PolyOp::Shr,
        BinOp::BitAnd => PolyOp::BitAnd,
        BinOp::BitOr => PolyOp::BitOr,
        BinOp::BitXor => PolyOp::BitXor,
        _ => return None,
    })
}
