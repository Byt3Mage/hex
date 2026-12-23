//! Calls: of functions by name, of methods, of values, and of builtins (spec
//! 9.8, 7.7).
//!
//! The arguments are checked from left to right against the types of the
//! parameters, each as far as the ones before tell it, and an argument that
//! needs the expected type, as a closure does, finds it there. What the call
//! is expected to give only helps: it fixes nothing that the result could
//! still be converted from.

use hex_syntax::{
    ast::{ExprId, ExprKind, FieldName, Ident, Lit, UnOp},
    list::List,
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Want,
    lookup::{Callee, DEREFS, Item, Shape},
    tree::{FnRef, Kind, Node},
};
use crate::{
    diagnostics::Reported,
    resolve::{DefId, DefKind, Res},
    types::{
        closures::{self, CallKind},
        items::ParamKind,
        subst::Subst,
        traits,
        ty::{Arg, Field, TraitRef, TyId, TyKind},
        values,
    },
};

/// The arguments of a call.
#[derive(Clone, Copy)]
struct Args<'a> {
    written: &'a [ExprId],
    /// What comes before them: the receiver of a method call.
    receiver: Option<Node>,
    /// What is written in `<...>`.
    inferred: Option<&'a [ExprId]>,
    /// Whether the receiver is the value in an optional, where lookup does not
    /// go on through `Deref` (spec 9.8.2).
    in_chain: bool,
}

/// One argument, ready to be checked.
#[derive(Clone, Copy)]
enum Given {
    Written(ExprId),
    /// A receiver, or an element of a tuple that is spread.
    Ready(Node),
}

impl Checker<'_> {
    pub fn call(
        &mut self,
        callee: ExprId,
        inferred: Option<List<ExprId>>,
        args: List<ExprId>,
        want: Want,
        span: Span,
    ) -> Node {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let args = Args {
            written: ast.list(args),
            receiver: None,
            inferred: inferred.map(|inferred| ast.list(inferred)),
            in_chain: false,
        };
        // `(parse<Test>)(x)` is a call of the function, and `(x.f)(y)` one of
        // the field.
        let mut head = callee;
        while let ExprKind::Paren(inner) = ast[head].kind {
            head = inner;
        }
        match ast[head].kind {
            ExprKind::Field { base, name: FieldName::Named(name) } if head == callee => {
                let receiver = self.expr(base, Want::Nothing);
                self.method(callee, receiver, name, args, want, span)
            }
            ExprKind::Instantiate { base, inferred } if args.inferred.is_none() => {
                let args = Args { inferred: Some(ast.list(inferred)), ..args };
                self.named_call(base, args, want, span)
            }
            ExprKind::Name(_) | ExprKind::Path { .. } => self.named_call(head, args, want, span),
            _ => {
                let callee = self.expr(callee, Want::Nothing);
                self.call_value(callee, args, want, span)
            }
        }
    }

    fn named_call(&mut self, name: ExprId, args: Args, want: Want, span: Span) -> Node {
        // A constant or a type function applied to compile-time arguments.
        if let Some(&Res::Def(def)) = self.res.names.get(&name)
            && self.db.def(def).kind == DefKind::Const
            && !self.db.param_shapes(def).is_empty()
        {
            let found = self.lower(|lower| lower.applied(name, def, args.written));
            return match found {
                Ok(args) => {
                    let args = self.erase_args(args);
                    let subst = Subst::of(def, args);
                    self.require(def, args, &subst, span);
                    self.constant_use(FnRef { def, args }, span)
                }
                Err(reported) => {
                    let ty = self.db.types.error(reported);
                    self.node(Kind::Error, ty, span)
                }
            };
        }
        match self.path(name) {
            Item::Fn(callee) => self.call_fn(callee, args, want, span),
            Item::Value(node) => self.call_value(node, args, want, span),
        }
    }

    fn erase_args(&mut self, args: List<Arg>) -> List<Arg> {
        let args: Vec<Arg> = self.db.types.list(args).to_vec();
        let args: Vec<Arg> = args.into_iter().map(|arg| self.db.types.erase_arg(arg)).collect();
        self.db.types.list_of(&args)
    }

    // ---------------------------------------------------------------------
    // Functions

    /// The function `callee` with an argument for each of its parameters that
    /// are known at compile time: what `inferred` writes, what is found
    /// later, and, among `args`, what the call gives in its `(...)`.
    fn instantiate(&mut self, callee: Callee, inferred: Option<&[ExprId]>, args: &[Given], span: Span) -> FnRef {
        let Callee { def, outer, .. } = callee;
        let generics = self.db.generics(def);
        let own = self.fresh_args(def);
        let mut all: Vec<Arg> = self.db.types.list(outer).to_vec();
        let start = all.len();
        all.extend_from_slice(self.db.types.list(own));
        let explicit: Vec<usize> = (0..generics.params.len())
            .filter(|&index| generics.params[index].position.is_none())
            .collect();
        if let Some(written) = inferred {
            let parsed = self.parsed.clone();
            let is_origin = |index: usize| matches!(generics.params[index].kind, ParamKind::Origin { .. });
            let gives_origins = written
                .iter()
                .any(|&expr| matches!(parsed.ast[expr].kind, ExprKind::Origin(_)));
            let explicit: Vec<usize> = explicit
                .into_iter()
                .filter(|&index| gives_origins || !is_origin(index))
                .collect();
            if explicit.len() != written.len() {
                let kind = BodyErrorKind::InferredCount {
                    name: self.db.name_of(def),
                    expected: explicit.len(),
                    found: written.len(),
                };
                self.error(span, kind);
            }
            for (&index, &expr) in explicit.iter().zip(written) {
                let so_far = self.db.types.list_of(&all);
                self.comptime_arg(FnRef { def, args: so_far }, index, expr, &mut all[start + index]);
            }
        }
        for (index, param) in generics.params.iter().enumerate() {
            let Some(position) = param.position else { continue };
            match args.get(position as usize) {
                Some(&Given::Written(expr)) => {
                    let so_far = self.db.types.list_of(&all);
                    self.comptime_arg(FnRef { def, args: so_far }, index, expr, &mut all[start + index]);
                }
                Some(&Given::Ready(node)) => {
                    let what = self.source(self.body[node].span);
                    self.error(self.body[node].span, BodyErrorKind::NotYet { what });
                }
                None => {}
            }
        }
        FnRef { def, args: self.db.types.list_of(&all) }
    }

    /// Makes the unknown argument `slot`, for the `index`th parameter of the
    /// function itself, what `expr` writes.
    fn comptime_arg(&mut self, so_far: FnRef, index: usize, expr: ExprId, slot: &mut Arg) {
        let Some(param) = self.db.generics(so_far.def).params.get(index).copied() else { return };
        let given = match param.kind {
            ParamKind::Type(_) => {
                let ty = self.lower(|lower| lower.ty(expr));
                Arg::Ty(self.db.types.erase(ty))
            }
            ParamKind::Value(ty) => {
                let subst = self.db.member_subst(so_far.def, so_far.args);
                let ty = self.put(&subst, ty);
                if self.is_error(ty) {
                    return;
                }
                if values::kind_of(self.db, ty).is_none() {
                    let span = self.span(expr);
                    let what = self.source(span);
                    self.error(span, BodyErrorKind::NotYet { what });
                    return;
                }
                match self.lower(|lower| lower.value_of(expr, ty)) {
                    Ok(value) => Arg::Value(value),
                    Err(_) => return,
                }
            }
            ParamKind::Origin { .. } => return,
        };
        let (own, given) = (self.db.types.list_of(&[*slot]), self.db.types.list_of(&[given]));
        self.unify_args(own, given);
        *slot = self.db.types.at(given, 0);
    }

    /// Asks for everything `callee` needs of its arguments.
    fn require_all(&mut self, callee: Callee, of: FnRef, subst: &Subst, span: Span) {
        let Some(parent) = self.db.impl_or_trait(of.def) else {
            self.require(of.def, of.args, subst, span);
            return;
        };
        let outer = self.db.types.list(callee.outer).to_vec();
        let own = self.db.types.list(of.args)[outer.len()..].to_vec();
        let own = self.db.types.list_of(&own);
        self.require(of.def, own, subst, span);
        let Some(self_ty) = callee.self_ty else {
            self.require(parent, callee.outer, subst, span);
            return;
        };
        let args = self.db.types.list_of(&outer[1..]);
        // A trait object is called through its vtable, though it need not
        // implement the whole trait (spec 8.3.5).
        if let TyKind::Any { traits, .. } = self.kind(self_ty) {
            let bounds = traits::elaborate(self.db, self.env, traits, self_ty);
            let listed = bounds.into_iter().find(|bound| bound.def == parent);
            if let Some(bound) = listed {
                self.unify_args(args, bound.args);
                if !traits::is_dynamic(self.db, of.def) {
                    let kind = BodyErrorKind::NotDynamic {
                        name: self.db.name_of(of.def),
                        why: self.not_dynamic(of.def),
                    };
                    self.error(span, kind);
                }
                return;
            }
        }
        let trait_ref = TraitRef {
            def: parent,
            args,
            fixed: List::EMPTY,
            notrap: false,
        };
        self.implements(self_ty, trait_ref, span);
        self.require(parent, args, subst, span);
    }

    /// Which condition of spec 8.3 the method `def` fails.
    fn not_dynamic(&mut self, def: DefId) -> &'static str {
        let signature = self.db.signature(def);
        let by_ref = signature
            .params
            .first()
            .is_some_and(|&first| matches!(self.db.types.kind(first), TyKind::Ref { .. }));
        if !self.db.param_shapes(def).is_empty() {
            "it has generic parameters"
        } else if !by_ref {
            "its first parameter is not `&Self` or `&mut Self`"
        } else {
            "its signature names `Self` again"
        }
    }

    /// Whether `def` is a method of the core trait `Drop`, or of an impl of it.
    fn is_drop(&mut self, def: DefId) -> bool {
        let Some(parent) = self.db.impl_or_trait(def) else { return false };
        let trait_def = match self.db.def(parent).kind {
            DefKind::Trait => Some(parent),
            _ => self.db.impl_header(parent).trait_ref.map(|trait_ref| trait_ref.def),
        };
        trait_def.is_some_and(|def| self.db.core_name(def) == Some("Drop"))
    }

    /// Whether `def` is declared `#[builtin]`.
    fn is_builtin(&mut self, def: DefId) -> bool {
        self.db.builtins.values().any(|&other| other == def)
    }

    fn call_fn(&mut self, callee: Callee, args: Args, want: Want, span: Span) -> Node {
        let mut given: Vec<Given> = args.receiver.map(Given::Ready).into_iter().collect();
        if !self.spread(args.written, &mut given) {
            return self.failed_here(span);
        }
        let def = callee.def;
        if self.is_drop(def) {
            return self.fail(span, BodyErrorKind::DropCall);
        }
        let of = self.instantiate(callee, args.inferred, &given, span);
        let subst = self.db.member_subst(def, of.args);
        self.require_all(callee, of, &subst, span);
        let signature = self.db.signature(def);
        let generics = self.db.generics(def);
        let is_comptime = |index: usize| {
            let mut positions = generics.params.iter().filter_map(|param| param.position);
            positions.any(|position| position as usize == index)
        };
        let comptime = (0..given.len()).filter(|&index| is_comptime(index)).count();
        let total = signature.params.len() + generics.params.iter().filter(|param| param.position.is_some()).count();
        let ret = self.put(&subst, signature.ret);
        let mut nodes = Vec::with_capacity(given.len());
        let runtime: Vec<Given> = given
            .iter()
            .enumerate()
            .filter(|&(index, _)| !is_comptime(index))
            .map(|(_, &given)| given)
            .collect();
        debug_assert_eq!(runtime.len() + comptime, given.len());
        let mut params = Vec::with_capacity(signature.params.len());
        for &param in &signature.params {
            params.push(self.put(&subst, param));
        }
        if given.len() != total {
            let kind = BodyErrorKind::ArgCount { expected: total, found: given.len() };
            self.error(span, kind);
        }
        let hints = self.hints(ret, want, &params);
        for (index, given) in runtime.into_iter().enumerate() {
            let node = match params.get(index) {
                Some(&param) => self.arg(given, param, hints.get(index).copied()),
                None => match given {
                    Given::Written(expr) => self.expr(expr, Want::Nothing),
                    Given::Ready(node) => node,
                },
            };
            nodes.push(node);
        }
        self.select();
        let foreign = signature.marks.abi.is_some_and(|abi| self.db.text(abi) == "C") && !self.db.has_default(def);
        let is_bitcast = self.db.name_of(def) == "bitcast" && self.is_builtin(def);
        let node = self.node(Kind::Call { callee: of, args: nodes }, ret, span);
        if !self.in_unsafe {
            if is_bitcast {
                self.after.bitcasts.push(node);
            } else if signature.marks.is_unsafe || foreign {
                self.error(
                    span,
                    BodyErrorKind::NeedsUnsafe { what: "a call of an `unsafe` function" },
                );
            }
        }
        node
    }

    /// What the types of the parameters would be if the result were the type
    /// that is wanted, which is not certain.
    fn hints(&mut self, ret: TyId, want: Want, params: &[TyId]) -> Vec<TyId> {
        let Some(want) = want.ty() else { return Vec::new() };
        let open = |this: &Self, ty| matches!(this.kind(ty), TyKind::Var { .. });
        if open(self, ret) || open(self, want) || !self.db.types.has_vars(Arg::Ty(ret)) {
            return Vec::new();
        }
        self.probe(|this| match this.unify(ret, want) {
            true => params.iter().map(|&param| this.resolve(param)).collect(),
            false => Vec::new(),
        })
    }

    /// The arguments `written`, with each `...t` replaced by the elements of
    /// `t`. `false` when one is not a tuple, which is reported.
    fn spread(&mut self, written: &[ExprId], out: &mut Vec<Given>) -> bool {
        let parsed = self.parsed.clone();
        for &expr in written {
            let ExprKind::Spread(tuple) = parsed.ast[expr].kind else {
                out.push(Given::Written(expr));
                continue;
            };
            match self.tuple_elements(tuple) {
                Some(nodes) => out.extend(nodes.into_iter().map(Given::Ready)),
                None => return false,
            }
        }
        true
    }

    /// The elements of the tuple `expr`, each read as `t.i` reads it. `None`
    /// when it is not a tuple, which is reported.
    pub fn tuple_elements(&mut self, expr: ExprId) -> Option<Vec<Node>> {
        let span = self.span(expr);
        let tuple = self.expr(expr, Want::Nothing);
        let tuple = self.peel(tuple, span);
        let ty = self.shallow(self.body[tuple].ty);
        let is_tuple = |fields: &[(Field, TyId)]| fields.iter().all(|(name, _)| matches!(name, Field::Index(_)));
        match self.db.types.kind(ty) {
            TyKind::Record { union: false, fields } if is_tuple(self.db.types.list(fields)) => {
                let fields = self.db.types.list(fields).to_vec();
                let mut nodes = Vec::with_capacity(fields.len());
                for (index, (_, ty)) in fields.into_iter().enumerate() {
                    nodes.push(self.node(Kind::Field { base: tuple, index: index as u32 }, ty, span));
                }
                Some(nodes)
            }
            TyKind::Error(_) => None,
            TyKind::Param(_) | TyKind::Assoc { .. } => {
                let what = self.source(span);
                self.error(span, BodyErrorKind::NotYet { what: format!("...{what}") });
                None
            }
            _ => {
                let ty = self.show(ty);
                self.error(span, BodyErrorKind::SpreadNeedsTuple { ty });
                None
            }
        }
    }

    /// The argument `given` for a parameter of the type `param`. `hint` is
    /// what the parameter may well be, where it is not known.
    fn arg(&mut self, given: Given, param: TyId, hint: Option<TyId>) -> Node {
        let node = match given {
            Given::Ready(node) => self.coerce(node, param),
            Given::Written(expr) => {
                if self.goals.iter().any(|goal| goal.is_new()) {
                    self.select();
                }
                match (self.kind(param), hint) {
                    (TyKind::Var { .. }, hint) => {
                        let node = self.expr(expr, Want::Hint(hint.unwrap_or(param)));
                        self.coerce(node, param)
                    }
                    _ => self.expr(expr, Want::To(param)),
                }
            }
        };
        self.passed(node)
    }

    /// `node` as an argument: a `&mut` in a place is borrowed again and not
    /// moved (spec 10.11.9).
    pub fn passed(&mut self, node: Node) -> Node {
        if self.body.is_place(node) && matches!(self.kind_of(node), TyKind::Ref { mutable: true, .. }) {
            let place = self.deref_of(node);
            return self.borrow(true, place);
        }
        node
    }

    /// A function used as a value.
    pub fn fn_value(&mut self, callee: Callee, inferred: Option<&[ExprId]>, span: Span) -> Node {
        let def = callee.def;
        if self.is_builtin(def) {
            return self.fail(span, BodyErrorKind::BuiltinValue);
        }
        if self.is_drop(def) {
            return self.fail(span, BodyErrorKind::DropCall);
        }
        let generics = self.db.generics(def);
        if generics.params.iter().any(|param| param.position.is_some()) {
            return self.fail(span, BodyErrorKind::ComptimeFnValue);
        }
        let of = self.instantiate(callee, inferred, &[], span);
        let subst = self.db.member_subst(def, of.args);
        self.require_all(callee, of, &subst, span);
        let signature = self.db.signature(def);
        let mut params = Vec::with_capacity(signature.params.len());
        for &param in &signature.params {
            params.push(self.put(&subst, param));
        }
        let ret = self.put(&subst, signature.ret);
        let params = self.db.types.list_of(&params);
        let ty = self.intern(TyKind::Fn { marks: signature.marks, params, ret });
        self.node(Kind::Fn(of), ty, span)
    }

    // ---------------------------------------------------------------------
    // Values

    /// A call of the value `callee`: a function value, a closure, or anything
    /// that implements a call trait.
    fn call_value(&mut self, callee: Node, args: Args, want: Want, span: Span) -> Node {
        let callee_span = self.body[callee].span;
        let callee = self.peel(callee, callee_span);
        let ty = self.shallow(self.body[callee].ty);
        let kind = self.db.types.kind(ty);
        if let Some(inferred) = args.inferred {
            let kind = BodyErrorKind::InferredCount {
                name: self.source(callee_span),
                expected: 0,
                found: inferred.len(),
            };
            self.error(span, kind);
        }
        match kind {
            TyKind::Error(_) => {
                for &arg in args.written {
                    self.expr(arg, Want::Nothing);
                }
                self.node(Kind::Error, ty, span)
            }
            TyKind::Fn { marks, params, ret } => {
                if marks.is_unsafe && !self.in_unsafe {
                    self.error(
                        span,
                        BodyErrorKind::NeedsUnsafe { what: "a call of an `unsafe` function" },
                    );
                }
                let params = self.db.types.list(params).to_vec();
                let args = self.value_args(&params, args, ret, want, span);
                self.node(Kind::CallValue { callee, args }, ret, span)
            }
            TyKind::Closure { id, args: own } => {
                let (params, ret) = closures::signature(self.db, self.env, id, own);
                let params = self.db.types.list(params).to_vec();
                let args = self.value_args(&params, args, ret, want, span);
                self.after.closure_calls.push(callee);
                self.node(Kind::CallTrait { callee, kind: None, args }, ret, span)
            }
            _ => self.call_through_trait(callee, ty, args, want, span),
        }
    }

    fn value_args(&mut self, params: &[TyId], args: Args, ret: TyId, want: Want, span: Span) -> Vec<Node> {
        let mut given = Vec::new();
        if !self.spread(args.written, &mut given) {
            return Vec::new();
        }
        if given.len() != params.len() {
            let kind = BodyErrorKind::ArgCount { expected: params.len(), found: given.len() };
            self.error(span, kind);
        }
        let hints = self.hints(ret, want, params);
        let mut nodes = Vec::with_capacity(given.len());
        for (index, &given) in given.iter().enumerate() {
            if let Some(&param) = params.get(index) {
                nodes.push(self.arg(given, param, hints.get(index).copied()));
            }
        }
        self.select();
        nodes
    }

    /// The strongest of the call traits that `ty` implements, with an unknown
    /// for its argument.
    fn call_trait(&mut self, ty: TyId) -> Option<(CallKind, DefId)> {
        for kind in [CallKind::Call, CallKind::CallMut, CallKind::CallOnce] {
            let Some(def) = self.db.core_def(kind.trait_name()) else { continue };
            if self.may_implement(ty, def) || self.lists(ty, def) {
                return Some((kind, def));
            }
        }
        None
    }

    /// Whether the trait object `ty` lists `def`, itself or through another.
    fn lists(&mut self, ty: TyId, def: DefId) -> bool {
        let TyKind::Any { traits, .. } = self.kind(ty) else { return false };
        let bounds = traits::elaborate(self.db, self.env, traits, ty);
        bounds.into_iter().any(|bound| bound.def == def)
    }

    fn call_through_trait(&mut self, callee: Node, ty: TyId, args: Args, want: Want, span: Span) -> Node {
        let Some((kind, def)) = self.call_trait(ty) else {
            let ty = self.show(ty);
            return self.fail(self.body[callee].span, BodyErrorKind::NotCallable { ty });
        };
        let tuple = self.fresh();
        let trait_args = self.db.types.list_of(&[Arg::Ty(tuple)]);
        let trait_ref = TraitRef {
            def,
            args: trait_args,
            fixed: List::EMPTY,
            notrap: false,
        };
        self.implements(ty, trait_ref, span);
        let ret = self.assoc(ty, def, trait_args, "Output");
        self.select();
        let nodes = match self.kind(tuple) {
            TyKind::Record { union: false, fields } => {
                let params: Vec<TyId> = self.db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
                self.value_args(&params, args, ret, want, span)
            }
            // Several impls take different arguments, so these tell which.
            _ => {
                let mut given = Vec::new();
                self.spread(args.written, &mut given);
                let mut nodes = Vec::with_capacity(given.len());
                for given in given {
                    let node = match given {
                        Given::Written(expr) => self.expr(expr, Want::Nothing),
                        Given::Ready(node) => node,
                    };
                    nodes.push(self.passed(node));
                }
                let tys: Vec<TyId> = nodes.iter().map(|&node| self.body[node].ty).collect();
                let tys = self.db.types.list_of(&tys);
                let own = traits::call_args(self.db, tys);
                self.unify_args(trait_args, own);
                self.select();
                nodes
            }
        };
        if kind == CallKind::CallMut {
            self.make_mutable(callee, span);
            self.after.changed.push((callee, false));
        }
        self.node(Kind::CallTrait { callee, kind: Some(kind), args: nodes }, ret, span)
    }

    // ---------------------------------------------------------------------
    // Methods

    /// `receiver.name(args)`, written with the callee `callee`.
    fn method(&mut self, callee: ExprId, receiver: Node, name: Ident, args: Args, want: Want, span: Span) -> Node {
        let at = self.body[receiver].span;
        // A number whose type nothing has told takes its default (spec 7.2.6).
        let peeled = self.behind_refs(self.body[receiver].ty);
        self.settle_number(peeled);
        let first = self.peel(receiver, at);
        let ty = self.shallow(self.body[first].ty);
        if self.is_error(ty) {
            for &arg in args.written {
                self.expr(arg, Want::Nothing);
            }
            return self.node(Kind::Error, ty, span);
        }
        let mut place = first;
        self.hidden = false;
        for _ in 0..=DEREFS {
            let ty = self.shallow(self.body[place].ty);
            let found = match self.find(ty, name.name, true, name.span) {
                Ok(found) => found.map(|found| self.callee_of(found, ty)),
                Err(reported) => {
                    let ty = self.db.types.error(reported);
                    return self.node(Kind::Error, ty, span);
                }
            };
            let found = found.or_else(|| {
                let def = *self.res.method_fns.get(&callee)?;
                let accepts = self.accepts(def, ty);
                accepts.then_some(Callee { def, outer: List::EMPTY, self_ty: None })
            });
            if let Some(found) = found {
                return self.call_method(found, place, args, want, span);
            }
            if let TyKind::Any { .. } = self.db.types.kind(ty)
                && let Some(node) = self.object_method(place, name, args, span)
            {
                return node;
            }
            let target = match args.in_chain {
                true => None,
                false => self.deref_target(place),
            };
            match target {
                Some(target) => {
                    let known = self.known(self.body[target].ty, at);
                    if self.is_error(known) {
                        return self.node(Kind::Error, known, span);
                    }
                    place = self.peel(target, at);
                }
                None => break,
            }
        }
        for &arg in args.written {
            self.expr(arg, Want::Nothing);
        }
        // A bound that is not found may be the one that has it.
        if matches!(self.db.types.kind(ty), TyKind::Param(_))
            && let Some(reported) = Reported::earlier(&self.res.diagnostics)
        {
            let ty = self.db.types.error(reported);
            return self.node(Kind::Error, ty, span);
        }
        let (ty, text) = (self.show(ty), self.db.text(name.name).to_string());
        let kind = match self.hidden {
            true => BodyErrorKind::PrivateMethod { name: text },
            false => BodyErrorKind::NoMethod { ty, name: text },
        };
        self.fail(name.span, kind)
    }

    /// A call of `callee` on `place`, which is borrowed as many times as its
    /// first parameter needs.
    fn call_method(&mut self, callee: Callee, place: Node, args: Args, want: Want, span: Span) -> Node {
        let signature = self.db.signature(callee.def);
        let generics = self.db.generics(callee.def);
        let takes = signature
            .params
            .first()
            .copied()
            .filter(|_| !generics.params.iter().any(|param| param.position == Some(0)));
        let Some(first) = takes else {
            let found = args.written.len() + 1;
            return self.fail(span, BodyErrorKind::ArgCount { expected: 0, found });
        };
        let mut layers = Vec::new();
        let mut ty = first;
        while let TyKind::Ref { mutable, to, .. } = self.db.types.kind(ty) {
            layers.push(mutable);
            ty = to;
        }
        let mut receiver = place;
        for (depth, mutable) in layers.into_iter().rev().enumerate() {
            if mutable && (depth == 0) {
                let at = self.body[place].span;
                self.make_mutable(place, at);
                self.after.changed.push((place, false));
            }
            receiver = self.borrow(mutable, receiver);
        }
        self.call_fn(callee, Args { receiver: Some(receiver), ..args }, want, span)
    }

    /// `x.cast(T)` and `x.typeid()` on a trait object (spec 8.6).
    fn object_method(&mut self, place: Node, name: Ident, args: Args, span: Span) -> Option<Node> {
        let mutable = match self.body[place].kind {
            Kind::Deref(node) => matches!(self.kind_of(node), TyKind::Ref { mutable: true, .. }),
            _ => return None,
        };
        match (self.db.text(name.name), args.written) {
            ("cast", &[to]) => {
                let to = self.lower(|lower| lower.value_ty(to));
                let to = self.db.types.erase(to);
                let to = self.reference(mutable, to);
                let ty = self.intern(TyKind::Optional(to));
                let object = self.borrow(mutable, place);
                Some(self.node(Kind::ObjectCast(object), ty, span))
            }
            ("typeid", &[]) => {
                let def = self.db.core_def("TypeId");
                let Some(def) = def else {
                    return Some(self.fail(span, BodyErrorKind::MissingCore { name: "TypeId".to_string() }));
                };
                let ty = self.intern(TyKind::Named { def, args: List::EMPTY });
                let object = self.borrow(false, place);
                Some(self.node(Kind::ObjectTypeId(object), ty, span))
            }
            _ => None,
        }
    }

    /// `base?.name` or `base?.name(args)` (spec 9.10.3).
    pub fn chain(
        &mut self,
        base: ExprId,
        name: FieldName,
        call: Option<(ExprId, Option<List<ExprId>>, List<ExprId>)>,
        want: Want,
        span: Span,
    ) -> Node {
        let at = self.span(base);
        let base = self.expr(base, Want::Nothing);
        let base = self.peel(base, at);
        let inner = match self.kind_of(base) {
            TyKind::Optional(inner) => inner,
            TyKind::Error(_) => return self.node(Kind::Error, self.body[base].ty, span),
            _ => {
                let ty = self.show(self.body[base].ty);
                return self.fail(at, BodyErrorKind::NotOptional { ty });
            }
        };
        let value = self.node(Kind::OptValue(base), inner, at);
        let body = match (call, name) {
            (None, name) => {
                let (name, at) = match name {
                    FieldName::Named(name) => (Field::Named(name.name), name.span),
                    FieldName::Index { index, span } => (Field::Index(index), span),
                };
                self.field(value, name, at, span)
            }
            (Some((callee, inferred, args)), FieldName::Named(name)) => {
                let parsed = self.parsed.clone();
                let args = Args {
                    written: parsed.ast.list(args),
                    receiver: None,
                    inferred: inferred.map(|inferred| parsed.ast.list(inferred)),
                    in_chain: true,
                };
                self.method(callee, value, name, args, want.hint(), span)
            }
            (Some(_), FieldName::Index { .. }) => return self.failed_here(span),
        };
        let ty = self.body[body].ty;
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        let ty = self.intern(TyKind::Optional(ty));
        self.node(Kind::OptChain { base, body }, ty, span)
    }

    // ---------------------------------------------------------------------
    // Builtins

    /// `@name(args)`
    pub fn builtin(&mut self, expr: ExprId, args: List<ExprId>, want: Want, span: Span) -> Node {
        let Some(&Res::Def(def)) = self.res.names.get(&expr) else {
            return self.failed_earlier(expr);
        };
        let parsed = self.parsed.clone();
        let args = parsed.ast.list(args);
        let name = self.db.name_of(def);
        let count = |this: &mut Self, expected: usize| {
            let kind = BodyErrorKind::ArgCount { expected, found: args.len() };
            this.fail(span, kind)
        };
        match name.as_str() {
            "raw" | "raw_mut" => {
                let &[place] = args else { return count(self, 1) };
                let mutable = name == "raw_mut";
                let place = self.expr(place, Want::Nothing);
                if !self.body.is_place(place) {
                    return self.fail(self.body[place].span, BodyErrorKind::NotAPlace);
                }
                self.borrowed(place, mutable, span);
                let to = self.body[place].ty;
                let ty = self.intern(TyKind::Raw { mutable, to });
                self.node(Kind::RawBorrow { mutable, place }, ty, span)
            }
            "tag" | "tagname" => {
                let &[value] = args else { return count(self, 1) };
                let at = self.span(value);
                let value = self.expr(value, Want::Nothing);
                let value = self.peel(value, at);
                let ty = self.shallow(self.body[value].ty);
                if self.is_error(ty) {
                    return self.node(Kind::Error, ty, span);
                }
                let Some(parts) = self.parts(ty).filter(|parts| parts.shape == Shape::Union) else {
                    let kind = BodyErrorKind::NoTag { name: name.clone(), ty: self.show(ty) };
                    return self.fail(at, kind);
                };
                let ty = match name.as_str() {
                    // The anonymous union of the same variants, each `void`.
                    "tag" => {
                        let void = self.void();
                        let variants: Vec<(Field, TyId)> = parts.fields.iter().map(|part| (part.name, void)).collect();
                        let fields = self.db.types.list_of(&variants);
                        self.intern(TyKind::Record { union: true, fields })
                    }
                    _ => {
                        let text = self.intern(TyKind::Str);
                        self.reference(false, text)
                    }
                };
                self.node(Kind::Special { def, args: vec![value] }, ty, span)
            }
            "field" | "typeof" | "offsetof" | "tagoffset" | "decl" | "error" | "typeinfo" | "decls" | "reify"
            | "construct" => {
                let what = self.source(span);
                self.fail(span, BodyErrorKind::NotYet { what })
            }
            _ => {
                let callee = Callee { def, outer: List::EMPTY, self_ty: None };
                let args = Args {
                    written: args,
                    receiver: None,
                    inferred: None,
                    in_chain: false,
                };
                self.call_fn(callee, args, want, span)
            }
        }
    }

    /// `&place` or `&mut place`. A payload of a union is borrowed where it is,
    /// and so is the field in `opt?.field` (spec 9.7.3, 9.10.7).
    pub fn borrow_written(&mut self, place: Node, mutable: bool, span: Span) -> Node {
        match self.body[place].kind {
            Kind::Payload { base, variant } => {
                if mutable {
                    self.make_mutable(base, span);
                    self.after.changed.push((base, false));
                }
                let TyKind::Optional(payload) = self.kind_of(place) else { return place };
                let to = self.reference(mutable, payload);
                let ty = self.intern(TyKind::Optional(to));
                self.node(Kind::PayloadRef { mutable, base, variant }, ty, span)
            }
            Kind::OptChain { base, body }
                if matches!(self.body[body].kind, Kind::Field { .. } | Kind::Payload { .. }) =>
            {
                let body = self.borrow_written(body, mutable, span);
                let ty = self.intern(TyKind::Optional(self.body[body].ty));
                self.node(Kind::OptChain { base, body }, ty, span)
            }
            _ => {
                self.borrowed(place, mutable, span);
                let ty = self.reference(mutable, self.body[place].ty);
                self.node(Kind::Borrow { mutable, place }, ty, span)
            }
        }
    }

    /// Why nothing is assigned to `node`, which is not a place.
    pub fn not_assigned(&mut self, node: Node, at: Span) -> BodyErrorKind {
        let Kind::Payload { base, variant } = self.body[node].kind else { return BodyErrorKind::NotAPlace };
        let name = match self.parts(self.body[base].ty) {
            Some(parts) => self.db.show_field(parts.fields[variant as usize].name),
            None => return BodyErrorKind::NotAPlace,
        };
        BodyErrorKind::AssignVariant { name, place: self.source(at) }
    }

    /// `place` is borrowed, `&mut` when `mutable`.
    pub fn borrowed(&mut self, place: Node, mutable: bool, span: Span) {
        let part = match self.body[place].kind {
            Kind::Index { base, .. } if matches!(self.kind_of(base), TyKind::Simd(..)) => Some("a lane of a vector"),
            Kind::Field { base, .. } => {
                let ty = self.body[base].ty;
                let packed = self.parts(ty).is_some_and(|parts| parts.shape == Shape::Packed);
                packed.then_some("a field of a packed struct")
            }
            _ => None,
        };
        if let Some(what) = part {
            self.error(span, BodyErrorKind::PartBorrow { what });
        }
        if mutable {
            self.make_mutable(place, span);
            self.after.changed.push((place, false));
        }
    }

    /// Whether `expr` is a number that is written, or `-` on one.
    pub fn written_number(&self, expr: ExprId) -> bool {
        let ast = &self.parsed.ast;
        let is_number = |expr: ExprId| {
            matches!(
                ast[expr].kind,
                ExprKind::Lit(Lit::Int(_) | Lit::Float(_)) | ExprKind::Suffixed { .. }
            )
        };
        match ast[expr].kind {
            ExprKind::Unary { op: UnOp::Neg, operand } => is_number(operand),
            _ => is_number(expr),
        }
    }
}
