//! Calls: functions used as values, their generic instantiation, calls of
//! functions, closures and `Call` values, and `@builtins`.
//!
//! Using a generic function gives every generic parameter, its own and
//! those of the impl or trait it belongs to, a fresh variable, and requires
//! the parameters' bounds of whatever the variables become. Explicit
//! inference, as in `parse<int>(s)`, fixes the function's own parameters.

use super::Checker;
use crate::{
    resolve::{DefId, DefKind, Res},
    sema::{
        errors::SemaErrorKind,
        items,
        poly::Poly,
        subst::Subst,
        thir::{Callee, FieldInit, TExprId, TExprKind},
        traits::{self, Answer},
        ty::{Arg, Fold, GenericId, List, PolyId, TraitRef, TyId, TyKind, Types, VarKind, fold_kind},
    },
    syntax::{ast::*, span::Span},
};

/// A generic function with its parameters given fresh variables.
pub(super) struct Instance {
    pub subst: Subst,
    /// The arguments of the impl or trait the function belongs to.
    pub parent: Vec<Arg>,
    /// The function's own arguments.
    pub own: Vec<Arg>,
    /// For a trait method, the variable that stands for `Self`.
    pub self_var: Option<TyId>,
}

impl Checker<'_> {
    /// Gives `def`'s generic parameters fresh variables and requires their
    /// bounds at `span`.
    pub(super) fn instantiate(&mut self, def: DefId, span: Span) -> Instance {
        let parent = self
            .db
            .def(def)
            .parent
            .filter(|&p| matches!(self.db.def(p).kind, DefKind::Impl | DefKind::Trait));
        let mut subst = Subst::new();
        let mut parent_args = Vec::new();
        let mut self_var = None;
        if let Some(parent) = parent {
            parent_args = self.fresh_args(parent);
            for (index, arg) in parent_args.iter().enumerate() {
                subst.insert(GenericId { owner: parent, index: index as u32 }, *arg);
            }
            if self.db.def(parent).kind == DefKind::Trait {
                let var = self.fresh();
                subst.insert(GenericId { owner: parent, index: GenericId::SELF }, Arg::Ty(var));
                self_var = Some(var);
            }
        }
        let own = self.fresh_args(def);
        for (index, arg) in own.iter().enumerate() {
            subst.insert(GenericId { owner: def, index: index as u32 }, *arg);
        }
        for owner in parent.into_iter().chain([def]) {
            self.require_bounds(owner, &subst, span);
        }
        if let (Some(parent), Some(var)) = (parent, self_var) {
            // A trait method needs `Self` to implement the trait.
            let args = self.db.types.intern_list(&parent_args);
            let bound = crate::sema::ty::TraitRef { def: parent, args, assoc: List::EMPTY };
            self.require_for(bound, var, span, Some(def));
        }
        Instance { subst, parent: parent_args, own, self_var }
    }

    /// Requires the bounds of `owner`'s type parameters, with `subst`
    /// giving the parameters their values.
    pub(super) fn require_bounds(&mut self, owner: DefId, subst: &Subst, span: Span) {
        let generics = self.db.generics(owner);
        for (index, param) in generics.params.iter().enumerate() {
            let Some(bounds) = param.bounds(self.db) else { continue };
            let param_ty = self.intern(TyKind::Param(GenericId { owner, index: index as u32 }));
            let ty = subst.ty(self.db, param_ty);
            for i in 0..bounds.len() {
                let bound = self.db.types.trait_ref(self.db.types.at(bounds, i));
                let bound = subst.trait_ref(self.db, bound);
                let bound = self.normalize_trait_ref(bound, span);
                self.require(bound, ty, span);
            }
        }
    }

    /// `bound` with its arguments and associated types normalized, so a
    /// bound naming another parameter's associated type, as
    /// `F: type(Call(struct { I::Item }))` does, compares with the type
    /// that associated type is.
    fn normalize_trait_ref(&mut self, bound: TraitRef, span: Span) -> TraitRef {
        let mark = self.db.types.begin();
        let args = self.db.types.list(bound.args).to_vec();
        for arg in args {
            let arg = match arg {
                Arg::Ty(ty) => Arg::Ty(self.normalize(ty, span)),
                value => value,
            };
            self.db.types.push(arg);
        }
        let args = self.db.types.finish(mark);
        let mark = self.db.types.begin();
        let assoc = self.db.types.list(bound.assoc).to_vec();
        for (item, ty) in assoc {
            let ty = self.normalize(ty, span);
            self.db.types.push((item, ty));
        }
        let assoc = self.db.types.finish(mark);
        TraitRef { def: bound.def, args, assoc }
    }

    /// The type and callee of the function `def` used at `span`. `self_ty`
    /// is the type the function was reached through, as in `List(int)::new`;
    /// `explicit` are explicit inference arguments.
    pub(super) fn instantiate_fn(
        &mut self,
        def: DefId,
        span: Span,
        self_ty: Option<TyId>,
        explicit: &[ExprId],
    ) -> (TyId, Callee) {
        let instance = self.instantiate(def, span);
        let parent = self.db.def(def).parent.expect("functions have a parent");
        if let Some(self_ty) = self_ty {
            match (self.db.def(parent).kind, instance.self_var) {
                (DefKind::Trait, Some(var)) => {
                    self.unify(span, var, self_ty);
                }
                (DefKind::Impl, _) => {
                    let impl_ty = self.db.impl_header(parent).self_ty;
                    let impl_ty = instance.subst.ty(self.db, impl_ty);
                    // An impl for the bare `any` covers every `any(..)`; its
                    // `Self` stays `any`, which every trait object coerces to.
                    let covers_any = matches!(self.kind(impl_ty), TyKind::Any(traits) if traits.is_empty())
                        && matches!(self.kind(self_ty), TyKind::Any(_));
                    if !covers_any {
                        self.unify(span, impl_ty, self_ty);
                    }
                }
                _ => {}
            }
        }
        if !explicit.is_empty() {
            self.explicit_args(def, span, &instance.own, explicit);
        }
        let sig = self.db.fn_sig(def);
        let params: Vec<TyId> = sig.params.iter().map(|&p| instance.subst.ty(self.db, p)).collect();
        let params: Vec<TyId> = params.into_iter().map(|p| self.normalize(p, span)).collect();
        let params = self.db.types.intern_list(&params);
        let ret = instance.subst.ty(self.db, sig.ret);
        let ret = self.normalize(ret, span);
        let all_args = self
            .db
            .types
            .collect(instance.parent.iter().chain(instance.own.iter()).copied());
        let callee = match (sig.attrs.intrinsic, instance.self_var) {
            (Some(which), _) => Callee::Intrinsic { which, args: all_args },
            (None, Some(self_var)) => Callee::Trait {
                method: def,
                self_ty: self_var,
                trait_args: self.db.types.intern_list(&instance.parent),
                args: self.db.types.intern_list(&instance.own),
            },
            (None, None) => Callee::Fn { def, args: all_args },
        };
        (self.intern(TyKind::Fn { params, ret }), callee)
    }

    /// `ty` with every associated type whose base still holds inference
    /// variables, such as `Self::Output` before `Self` is known, replaced
    /// by a fresh variable. The variable is tied to the associated type by
    /// an obligation, so it is fixed once the base is known, and meanwhile
    /// unifies like any other type, as when `Add::add` is used as a value
    /// of a known `fn` type.
    pub(super) fn normalize(&mut self, ty: TyId, span: Span) -> TyId {
        let mut fold = Normalize { checker: self, span };
        fold.fold_ty(ty)
    }

    /// Fixes a function's own generic arguments from `f<A, B>(...)`.
    fn explicit_args(&mut self, def: DefId, span: Span, own: &[Arg], explicit: &[ExprId]) {
        if own.len() != explicit.len() {
            let name = self
                .db
                .name(self.db.def(def).name.expect("functions are named"))
                .to_string();
            let (expected, found) = (own.len(), explicit.len());
            self.error(span, SemaErrorKind::WrongGenericCount { name, expected, found });
            return;
        }
        for (&arg, &written) in own.iter().zip(explicit) {
            self.bind_explicit(arg, written);
        }
    }

    /// Gives the value argument `var`, still a variable, the value of
    /// `written` computed at compile time as a `ty`: an argument that is
    /// not a number, such as a `&str` or a `&TypeInfo`, or a number that is
    /// not written as a value a type can hold, such as a call. It is
    /// computed on its own (`comptime_arg`), for each instance when it
    /// depends on generic parameters.
    fn bind_computed(&mut self, var: PolyId, written: ExprId, ty: TyId) {
        let value = self.comptime_arg(written, ty).unwrap_or_else(|| {
            // The argument stands for the error already reported, so it is
            // not reported again as unknown.
            Poly::constant(0)
        });
        let value = self.db.types.intern_poly(value);
        let _ = self.infer.unify_values(&mut self.db.types, var, value);
    }

    /// Whether `expr` is written as a value a type can hold: a number,
    /// `bool` or `char` literal, a name that is not a local, a path, or
    /// integer arithmetic on those (see `Lower::value`). Any other comptime
    /// argument, such as a call or the item of a `comptime for`, is
    /// computed on its own.
    fn is_type_value(&self, expr: ExprId) -> bool {
        match &self.parsed.ast[expr].kind {
            ExprKind::Paren(inner) | ExprKind::Unary { op: UnOp::Neg, operand: inner } => self.is_type_value(*inner),
            ExprKind::Name(_) => !matches!(self.res.names.get(&expr), Some(Res::Local(_))),
            ExprKind::Lit(Lit::Int(_) | Lit::Bool(_) | Lit::Char(_)) | ExprKind::Path { .. } => true,
            ExprKind::Binary { op, lhs, rhs } => {
                !matches!(
                    op,
                    BinOp::Eq
                        | BinOp::Ne
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Gt
                        | BinOp::Ge
                        | BinOp::And
                        | BinOp::Or
                        | BinOp::Concat
                ) && self.is_type_value(*lhs)
                    && self.is_type_value(*rhs)
            }
            _ => false,
        }
    }

    /// Gives the generic argument `arg`, still a variable, the type or
    /// value written as `written`.
    pub(super) fn bind_explicit(&mut self, arg: Arg, written: ExprId) {
        match arg {
            Arg::Ty(var) => {
                let ty = self.lower_ty(written);
                let span = self.span(written);
                self.unify(span, var, ty);
            }
            Arg::Value(var) => match self.lower_value(written) {
                Some(value) => {
                    let value = self.db.types.intern_poly(value);
                    if self.infer.unify_values(&mut self.db.types, var, value).is_err() {
                        let what = self.text(written);
                        self.fail(written, SemaErrorKind::NotAValue { what });
                    }
                }
                // Reported; the argument stands for the error, so it is not
                // reported again as unknown.
                None => {
                    let zero = self.db.types.constant(0);
                    let _ = self.infer.unify_values(&mut self.db.types, var, zero);
                }
            },
        }
    }

    /// A function item used as a value, as in `f` or `List(int)::new`.
    pub(super) fn item_value(
        &mut self,
        expr: ExprId,
        def: DefId,
        self_ty: Option<TyId>,
        explicit: &[ExprId],
    ) -> TExprId {
        let span = self.span(expr);
        let (ty, callee) = self.instantiate_fn(def, span, self_ty, explicit);
        self.fn_node(expr, callee, ty)
    }

    // ---------------------------------------------------------------------
    // Calls

    pub(super) fn call(
        &mut self,
        expr: ExprId,
        callee: ExprId,
        explicit: Option<&[ExprId]>,
        args: &[ExprId],
        hint: Option<TyId>,
    ) -> TExprId {
        let ast = self.ast();
        let explicit = explicit.unwrap_or(&[]);
        if let Some(&Res::Def(def)) = self.res.names.get(&callee)
            && self.db.def(def).kind == DefKind::Const
            && !self.db.generics(def).params.is_empty()
        {
            if !explicit.is_empty() {
                let name = self.text(callee);
                let found = explicit.len();
                return self.fail(expr, SemaErrorKind::WrongGenericCount { name, expected: 0, found });
            }
            return self.const_application(expr, callee, def, args);
        }
        let callee = match ast.ast[callee].kind {
            ExprKind::Field { base, name } => return self.method_call(expr, callee, base, name, args, hint, false),
            ExprKind::OptField { base, name } => return self.method_call(expr, callee, base, name, args, hint, true),
            ExprKind::Name(_) => self.name_value(callee, explicit),
            ExprKind::Path { base, name } => self.path_value(callee, base, name, explicit),
            _ => self.expr(callee, None),
        };
        let Some(args) = self.comptime_args(expr, callee, args, 0) else {
            let span = self.span(expr);
            return self.error_node(span);
        };
        self.call_value(expr, callee, &args, hint)
    }

    /// Gives the comptime parameters of the function the node `callee`
    /// names their arguments, at their positions among `args`, and gives
    /// the arguments passed at run time. Argument `i` is for parameter
    /// `i + first`, so a method call, whose receiver is not among `args`,
    /// passes 1. A callee that is not such a function takes every argument
    /// at run time. `None` after reporting a wrong number of arguments.
    pub(super) fn comptime_args(
        &mut self,
        expr: ExprId,
        callee: TExprId,
        args: &[ExprId],
        first: usize,
    ) -> Option<Vec<ExprId>> {
        let TExprKind::Fn(Callee::Fn { def, args: generic_args }) = self.out[callee].kind else {
            return Some(args.to_vec());
        };
        self.bind_comptime_args(expr, def, generic_args, args, first)
    }

    /// `comptime_args` for a call of the function `def`, whose generic
    /// arguments, still variables, are `generic_args`.
    pub(super) fn bind_comptime_args(
        &mut self,
        expr: ExprId,
        def: DefId,
        generic_args: List<Arg>,
        args: &[ExprId],
        first: usize,
    ) -> Option<Vec<ExprId>> {
        let comptime = items::comptime_positions(self.db, def);
        if comptime.is_empty() {
            return Some(args.to_vec());
        }
        // The function's own arguments come after its impl's or trait's.
        let own_start = generic_args.len() - self.db.generics(def).params.len();
        let expected = (comptime.len() + self.db.fn_sig(def).params.len()) - first;
        if args.len() != expected {
            self.fail(expr, SemaErrorKind::WrongCallArgs { expected, found: args.len() });
            self.check_args_loosely(args);
            // The comptime arguments stand for the error already reported,
            // so they are not reported again as unknown.
            for (_, index) in comptime {
                match self.db.types.at(generic_args, own_start + index) {
                    Arg::Ty(var) => {
                        let span = self.span(expr);
                        self.unify(span, var, TyId::ERROR);
                    }
                    Arg::Value(var) => {
                        let zero = self.db.types.constant(0);
                        let _ = self.infer.unify_values(&mut self.db.types, var, zero);
                    }
                }
            }
            return None;
        }
        let generics = self.db.generics(def);
        for (position, index) in comptime {
            let arg = self.db.types.at(generic_args, own_start + index);
            let written = args[position - first];
            let ty = generics.params[index].ty;
            match arg {
                Arg::Value(var) if !items::is_scalar(self.db, ty) || !self.is_type_value(written) => {
                    self.bind_computed(var, written, ty)
                }
                _ => self.bind_explicit(arg, written),
            }
        }
        Some(items::runtime_args(self.db, def, args, first))
    }

    /// Calls the value of the node `callee` with `args`: a function item
    /// directly, a function or closure value through its pointer, and a
    /// value whose type implements `Call` as `Call::call(&callee, (args))`.
    fn call_value(&mut self, expr: ExprId, callee: TExprId, args: &[ExprId], hint: Option<TyId>) -> TExprId {
        let ty = self.ty_of(callee);
        let span = self.span(expr);
        let node = match self.known_kind(ty) {
            TyKind::Fn { params, ret } | TyKind::Closure { params, ret, .. } => {
                let params = self.db.types.list(params).to_vec();
                let Some(args) = self.check_args(expr, &params, args, ret, hint) else {
                    return self.error_node(span);
                };
                let kind = match self.out[callee].kind {
                    TExprKind::Fn(item) => TExprKind::Call { callee: item, args },
                    _ => TExprKind::CallValue { callee, args },
                };
                self.node(kind, ret, span)
            }
            TyKind::Error => {
                self.check_args_loosely(args);
                return self.error_node(span);
            }
            TyKind::Var(_, VarKind::Any) => {
                self.check_args_loosely(args);
                let span = self.out[callee].span;
                self.error(span, SemaErrorKind::TypeAnnotationsNeeded);
                return self.error_node(span);
            }
            _ => match self.call_trait(ty) {
                Some((params, tuple_ty, ret, method)) => {
                    let Some(args) = self.check_args(expr, &params, args, ret, hint) else {
                        return self.error_node(span);
                    };
                    let fields: Vec<FieldInit> = self
                        .out
                        .list(args)
                        .iter()
                        .enumerate()
                        .map(|(index, &value)| FieldInit { index: index as u32, value })
                        .collect();
                    let fields = self.list(&fields);
                    let tuple = self.node(TExprKind::Struct { fields }, tuple_ty, span);
                    let reference = self.intern(TyKind::Ref { mutable: false, to: ty });
                    let receiver = self.node(TExprKind::Borrow { place: callee, mutable: false }, reference, span);
                    let args = self.list(&[receiver, tuple]);
                    self.node(TExprKind::Call { callee: method, args }, ret, span)
                }
                None => {
                    self.check_args_loosely(args);
                    let ty = self.show(ty);
                    let span = self.out[callee].span;
                    self.error(span, SemaErrorKind::NotCallable { ty });
                    return self.error_node(span);
                }
            },
        };
        let ret = self.ty_of(node);
        if !self.comptime && self.is_type(ret) {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::TypeAtRunTime { what });
        }
        node
    }

    /// The parameters, argument tuple type, return type and `call` method
    /// of a value whose type implements `Call`, such as a parameter
    /// bounded by `fn(int): bool`.
    fn call_trait(&mut self, ty: TyId) -> Option<(Vec<TyId>, TyId, TyId, Callee)> {
        let call = self.core("Call");
        let ty = self.resolved(ty);
        let args_var = self.fresh();
        let asked = self.db.types.intern_list(&[Arg::Ty(args_var)]);
        let Answer::Yes(found) = traits::solve(self.db, call, asked, ty) else {
            return None;
        };
        let &[Arg::Ty(args_ty)] = self.db.types.list(found.trait_args) else { return None };
        let TyKind::Record { fields, .. } = self.kind(args_ty) else { return None };
        let params = self.db.types.list(fields).iter().map(|&(_, t)| t).collect();
        let output_name = self.db.interner.intern("Output");
        let output = items::child_named(self.db, call, output_name, DefKind::Const)?;
        // A bound that leaves `Output` open, as `F: type(Call(struct { T }))`
        // does, gives it as `F::Output`.
        let ret = match traits::assoc_of(self.db, ty, found.trait_args, output) {
            Some(ret) => ret,
            None => self.intern(TyKind::Assoc { of: ty, args: found.trait_args, item: output }),
        };
        let call_name = self.db.interner.intern("call");
        let method = items::child_named(self.db, call, call_name, DefKind::Fn)?;
        let callee = Callee::Trait {
            method,
            self_ty: ty,
            trait_args: found.trait_args,
            args: List::EMPTY,
        };
        Some((params, args_ty, ret, callee))
    }

    /// Checks the arguments of a call against the parameters, giving their
    /// nodes; `None` after reporting a wrong number of them. The expected
    /// result type is unified with `ret` first, when it fits, so it can
    /// guide the arguments, as in `@alloc(.{ x: 0.0 })` for a `&mut Vec2`.
    pub(super) fn check_args(
        &mut self,
        expr: ExprId,
        params: &[TyId],
        args: &[ExprId],
        ret: TyId,
        hint: Option<TyId>,
    ) -> Option<List<TExprId>> {
        if params.len() != args.len() {
            let (expected, found) = (params.len(), args.len());
            self.fail(expr, SemaErrorKind::WrongCallArgs { expected, found });
            self.check_args_loosely(args);
            return None;
        }
        if let Some(hint) = hint {
            let snapshot = self.infer.snapshot();
            if self.infer.unify(&mut self.db.types, ret, hint).is_err() {
                self.infer.rollback(snapshot);
            }
        }
        let at = self.begin::<TExprId>();
        for (&arg, &param) in args.iter().zip(params) {
            let node = self.check_expr(arg, param);
            self.push(node);
        }
        Some(self.finish_list(at))
    }

    /// Checks arguments whose parameters are unknown, so their own errors
    /// are still found.
    pub(super) fn check_args_loosely(&mut self, args: &[ExprId]) {
        for &arg in args {
            self.expr(arg, None);
        }
    }

    // ---------------------------------------------------------------------
    // Builtins

    /// `@name(args)`: a call of the function `name` bound at the root of `core`
    /// marked `#[builtin]`, checked as an ordinary call of it.
    pub(super) fn builtin(&mut self, expr: ExprId, name: Ident, args: &[ExprId], hint: Option<TyId>) -> TExprId {
        let text = self.db.name(name.name).to_string();
        let Some(def) = self.builtin_fn(&text) else {
            self.check_args_loosely(args);
            return self.fail(expr, SemaErrorKind::UnknownBuiltin { name: text });
        };
        if let Some(which) = self.db.fn_sig(def).attrs.special {
            return self.special(expr, def, which, args);
        }
        let span = self.span(expr);
        let (ty, callee) = self.instantiate_fn(def, span, None, &[]);
        let TyKind::Fn { params, ret } = self.kind(ty) else {
            unreachable!("functions have function types")
        };
        // Like any call, a comptime parameter such as the `T: type` of
        // `@typename(T)` takes its argument from its place among `args`.
        let generic_args = match callee {
            Callee::Fn { args, .. } | Callee::Intrinsic { args, .. } => args,
            _ => unreachable!("a builtin is a function"),
        };
        let Some(args) = self.bind_comptime_args(expr, def, generic_args, args, 0) else {
            return self.error_node(span);
        };
        let params = self.db.types.list(params).to_vec();
        let Some(args) = self.check_args(expr, &params, &args, ret, hint) else {
            return self.error_node(span);
        };
        self.node(TExprKind::Call { callee, args }, ret, span)
    }

    /// The function `name` bound at the root of `core` and marked
    /// `#[builtin]`.
    fn builtin_fn(&mut self, name: &str) -> Option<DefId> {
        let def = self.db.core_root(name)?;
        let is_builtin = (self.db.def(def).kind == DefKind::Fn) && self.db.fn_sig(def).attrs.builtin;
        is_builtin.then_some(def)
    }
}

/// The fold behind `Checker::normalize`.
struct Normalize<'c, 'db> {
    checker: &'c mut Checker<'db>,
    span: Span,
}

impl Fold for Normalize<'_, '_> {
    fn types(&mut self) -> &mut Types {
        &mut self.checker.db.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        let kind = self.checker.db.types.kind(ty);
        let folded = fold_kind(kind, self);
        if let TyKind::Call { def, args } = folded {
            // A type function whose arguments are known by now runs.
            let checker = &mut *self.checker;
            let mark = checker.db.types.begin();
            for i in 0..args.len() {
                let arg = match checker.db.types.at(args, i) {
                    Arg::Ty(ty) => Arg::Ty(checker.resolved(ty)),
                    Arg::Value(value) => Arg::Value(checker.infer.resolve_value(&mut checker.db.types, value)),
                };
                checker.db.types.push(arg);
            }
            let args = checker.db.types.finish(mark);
            return match checker.db.type_call(def, args) {
                Some(found) => found,
                None => checker.db.types.intern(TyKind::Call { def, args }),
            };
        }
        let TyKind::Assoc { of, args, item } = folded else {
            return self.checker.db.types.intern(folded);
        };
        if !self.checker.has_vars(of) {
            // Known now, unless `of` is generic and its bounds leave the
            // type abstract, as `T::Output` is.
            let of = self.checker.resolved(of);
            return match crate::sema::traits::assoc_of(self.checker.db, of, args, item) {
                Some(found) => found,
                None => self.checker.db.types.intern(TyKind::Assoc { of, args, item }),
            };
        }
        let var = self.checker.fresh();
        let trait_def = self
            .checker
            .db
            .def(item)
            .parent
            .expect("an associated type belongs to its trait");
        let assoc = self.checker.db.types.intern_list(&[(item, var)]);
        let bound = crate::sema::ty::TraitRef { def: trait_def, args, assoc };
        self.checker.require(bound, of, self.span);
        var
    }
}
