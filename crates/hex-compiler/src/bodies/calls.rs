//! Calls: of functions by name, of methods, and of values (spec 9.8).
//!
//! The arguments are checked from left to right against the types of the
//! parameters, each as far as the ones before tell it, and an argument that
//! needs the expected type, as a closure does, finds it there. What the call
//! is expected to give only helps: it fixes nothing that the result could
//! still be converted from.

use hex_syntax::{
    ast::{ExprId, ExprKind, FieldName, Ident},
    list::List,
    span::Span,
    symbol::Symbol,
};

use super::{
    BodyErrorKind, Checker, Want,
    lookup::{Callee, Item},
    places::DEREFS,
    tree::{Coercion, FnRef, Kind, Node},
};
use crate::{
    diagnostics::Reported,
    resolve::{Def, DefId, DefKind, Res},
    types::{
        closures::{self, CallKind},
        items::{ConstKind, ParamKind},
        subst::Subst,
        traits::{self, Answer},
        ty::{Arg, Field, FnMarks, TyId, TyKind, ValueId},
        value::Value,
        values,
    },
};

/// The arguments of a call.
#[derive(Clone, Copy)]
pub struct Args<'a> {
    written: &'a [ExprId],
    /// What comes before them: the receiver of a method call.
    receiver: Option<Node>,
    /// What is written in `<...>`.
    inferred: Option<&'a [ExprId]>,
    /// Whether the receiver is the value in an optional, where lookup does not
    /// go on through `Deref` (spec 9.8.2).
    in_chain: bool,
}

impl Args<'_> {
    /// Those written in the `(...)` alone.
    pub fn of(written: &[ExprId]) -> Args<'_> {
        Args {
            written,
            receiver: None,
            inferred: None,
            in_chain: false,
        }
    }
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
            inferred: inferred.map(|inferred| ast.list(inferred)),
            ..Args::of(ast.list(args))
        };
        // `(parse<Test>)(x)` is a call of the function, and `(x.f)(y)` one of
        // the field.
        let mut head = callee;
        while let ExprKind::Paren(inner) = ast[head].kind {
            head = inner;
        }
        match ast[head].kind {
            ExprKind::Field { base, name: FieldName::Named(name) } if head == callee => {
                if let Some(&Res::Def(def)) = self.res.names.get(&base)
                    && (self.db.text(name.name) == "with")
                    && self.db.has_attr(def, "thread_local")
                {
                    return self.with_local(def, args.written, span);
                }
                let receiver = self.expr(base, Want::Nothing);
                self.method(callee, receiver, name, args, want, span)
            }
            ExprKind::Instantiate { base, inferred } if args.inferred.is_none() => {
                let args = Args { inferred: Some(ast.list(inferred)), ..args };
                self.named_call(base, args, want, span)
            }
            ExprKind::Name(_) | ExprKind::Path { .. } => self.named_call(head, args, want, span),
            ExprKind::Builtin { .. } if self.is_decl_call(head) => self.named_call(head, args, want, span),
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
                    // Its arguments were checked with the rest of what is written.
                    let args = self.erase_args(args);
                    self.constant_use(FnRef { def, args }, span)
                }
                Err(reported) => {
                    let ty = self.db.types.error(reported);
                    self.node(Kind::Error, ty, span)
                }
            };
        }
        match self.item(name) {
            Item::Fn(callee) => self.call_fn(callee, args, want, span),
            // It is known only in an instance.
            Item::Value(node) if !self.depends.is_empty() => node,
            Item::Value(node) => self.call_value(node, args, want, span),
            Item::Open(def) => self.applied_decl(name, def, args.written, span),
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
    /// later, and, among `args`, what the call gives in its `(...)`. Those that the code
    /// computes are given beside it, by the number of their parameter. `None` when one that
    /// is written has an error, since nothing stands for its value.
    fn instantiate(
        &mut self,
        callee: Callee,
        inferred: Option<&[ExprId]>,
        args: &[Given],
        span: Span,
    ) -> Option<(FnRef, Vec<(u32, Node)>)> {
        let Callee { def, outer, written: own_written, .. } = callee;
        if let Some(ty) = own_written {
            self.after.written.push((span, def, super::Written::Own(ty)));
        }
        let generics = self.db.generics(def);
        let own = self.fresh_args(def);
        let mut all: Vec<Arg> = self.db.types.list(outer).to_vec();
        let start = all.len();
        let mut is_right = true;
        let mut later = Vec::new();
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
                let so_far = FnRef { def, args: self.db.types.list_of(&all) };
                is_right &= self.comptime_arg(so_far, index, expr, &mut all[start + index], &mut later);
                if self.is_later(expr) {
                    continue;
                }
                let given = match generics.params[index].kind {
                    ParamKind::Type(_) => Arg::Ty(self.lower(|lower| lower.ty(expr))),
                    ParamKind::Origin { .. } if let ExprKind::Origin(origin) = self.parsed.ast[expr].kind => {
                        let origin = Arg::Origin(self.lower(|lower| lower.origin(origin)));
                        all[start + index] = self.given(origin);
                        origin
                    }
                    _ => continue,
                };
                if self.db.types.has_origins(given) {
                    self.after
                        .written
                        .push((span, def, super::Written::Arg(start + index, given)));
                }
            }
        }
        for (index, param) in generics.params.iter().enumerate() {
            let Some(position) = param.position else { continue };
            match args.get(position as usize) {
                Some(&Given::Written(expr)) => {
                    let so_far = FnRef { def, args: self.db.types.list_of(&all) };
                    is_right &= self.comptime_arg(so_far, index, expr, &mut all[start + index], &mut later);
                }
                Some(&Given::Ready(node)) => {
                    self.error(self.body[node].span, BodyErrorKind::SpreadComptime);
                    is_right = false;
                }
                None => {}
            }
        }
        is_right.then(|| (FnRef { def, args: self.db.types.list_of(&all) }, later))
    }

    /// Makes the unknown argument `slot`, for the `index`th parameter of the
    /// function itself, what `expr` writes, or adds it to `later` when the code computes it.
    /// `false` when that has an error.
    fn comptime_arg(
        &mut self,
        so_far: FnRef,
        index: usize,
        expr: ExprId,
        slot: &mut Arg,
        later: &mut Vec<(u32, Node)>,
    ) -> bool {
        // Too many of them were reported.
        let Some(param) = self.db.generics(so_far.def).params.get(index).copied() else { return true };
        let given = match param.kind {
            ParamKind::Type(_) => match self.type_arg(expr, index, later) {
                Some(given) => given,
                None => return false,
            },
            ParamKind::Value(ty) => {
                if self.knows_type(so_far.def, ty, later, self.span(expr)).is_none() {
                    return false;
                }
                let subst = self.db.member_subst(so_far.def, so_far.args);
                let ty = self.put(&subst, ty);
                if self.is_error(ty) {
                    return false;
                }
                let depends = self.depends.len();
                match self.number_arg(expr, ty, index, later) {
                    Some(given) => given,
                    // One that depends on parameters is found in each instance.
                    None => return self.depends.len() > depends,
                }
            }
            ParamKind::Origin { .. } => return true,
        };
        let (own, given) = (self.db.types.list_of(&[*slot]), self.db.types.list_of(&[given]));
        self.unify_args(own, given);
        *slot = self.db.types.at(given, 0);
        true
    }

    /// The value `expr` for a parameter of the type `ty` that is known at compile time.
    /// `None` when it has an error, or depends on parameters itself, which are then
    /// added to `Checker::depends`.
    pub fn value_arg(&mut self, expr: ExprId, ty: TyId) -> Option<ValueId> {
        let ty = self.resolve(ty);
        if values::kind_of(self.db, ty).is_some() {
            let before = self.body.diagnostics.len();
            let around = self.asked_on.replace(Vec::new());
            let value = self.lower(|lower| lower.value_of(expr, ty)).ok();
            let on = std::mem::replace(&mut self.asked_on, around).unwrap_or_default();
            if !on.is_empty() {
                // It is computed in each instance.
                self.body.diagnostics.truncate(before);
                self.depends.extend(on);
            }
            return value;
        }
        let at = self.span(expr);
        let ty = self.with_length_of(ty, expr);
        let ty = self.with_function_of(ty, expr)?;
        let is_known = !self.db.types.has_vars(Arg::Ty(ty));
        let takes = if is_known { None } else { self.taken_by_closure(ty, expr) };
        let mut of = self.value(at, |inner| {
            let want = match takes {
                Some((marks, params)) => {
                    let ret = inner.fresh();
                    Want::To(inner.intern(TyKind::Fn { marks, params, ret }))
                }
                None if is_known => Want::To(ty),
                None => Want::Nothing,
            };
            inner.expr(expr, want)
        })?;
        let mut found = self.value_ty(of);
        if !is_known {
            // What it is tells the rest of the type, which it is then made one of.
            let before = self.body.diagnostics.len();
            let own = self.node(Kind::Void, found, at);
            self.coerce(own, ty);
            let ty = self.resolve(ty);
            if self.body.diagnostics.len() > before {
                return None;
            }
            if ty != found {
                of = self.value(at, |inner| inner.expr(expr, Want::To(ty)))?;
                found = ty;
            }
        }
        let (of, on) = self.db.settled(of);
        if !on.is_empty() {
            self.depends.extend(on);
            return None;
        }
        let Some(data) = self.computed(of) else {
            self.failed_already(self.span(expr));
            return None;
        };
        let data = self.db.same_data(data, found)?;
        Some(self.db.types.intern_value(Value::data(data)))
    }

    /// What the closure `expr` takes, when it is to be a function of the type `ty`, of which only the
    /// result may be unknown: its body tells that.
    fn taken_by_closure(&mut self, ty: TyId, expr: ExprId) -> Option<(FnMarks, List<TyId>)> {
        let TyKind::Fn { marks, params, .. } = self.db.types.kind(ty) else { return None };
        let types = &self.db.types;
        let is_known = types.list(params).iter().all(|&param| !types.has_vars(Arg::Ty(param)));
        (is_known && matches!(self.parsed.ast[expr].kind, ExprKind::Closure { .. })).then_some((marks, params))
    }

    /// `ty`, what the value `expr` is to be. When only the length of an array is unknown in it,
    /// the elements that are written tell that, and then the rest helps to infer them.
    fn with_length_of(&mut self, ty: TyId, expr: ExprId) -> TyId {
        let parsed = self.parsed.clone();
        if let (TyKind::Array(_, len), ExprKind::Array(items)) = (self.db.types.kind(ty), parsed.ast[expr].kind) {
            let count = self.db.types.intern_value(Value::constant(items.len() as i128));
            self.equate_values(len, count);
        }
        self.resolve(ty)
    }

    /// `ty`, what the value `expr` is to be. When that is an array of functions whose type is not
    /// known, the first one that is written tells it, since each declared function has a type of
    /// its own. `None` when that one has an error.
    fn with_function_of(&mut self, ty: TyId, expr: ExprId) -> Option<TyId> {
        let parsed = self.parsed.clone();
        if let (TyKind::Array(elem, _), ExprKind::Array(items)) = (self.db.types.kind(ty), parsed.ast[expr].kind)
            && let TyKind::Fn { .. } = self.db.types.kind(elem)
            && self.db.types.has_vars(Arg::Ty(elem))
            && let Some(&first) = parsed.ast.list(items).first()
        {
            let at = self.span(first);
            let of = self.value(at, |inner| inner.expr(first, Want::Nothing))?;
            let found = self.value_ty(of);
            let own = self.node(Kind::Void, found, at);
            self.coerce(own, elem);
        }
        Some(self.resolve(ty))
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
        if let Some(listed) = self.listed(self_ty, parent)
            && self.unify_args(args, listed)
        {
            if !traits::is_dynamic(self.db, of.def) {
                let kind = BodyErrorKind::NotDynamic {
                    name: self.db.name_of(of.def),
                    why: self.not_dynamic(of.def),
                };
                self.error(span, kind);
            }
            return;
        }
        self.implements(self_ty, parent, args, span);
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
    pub fn is_builtin(&mut self, def: DefId) -> bool {
        self.db.builtins.values().any(|&other| other == def)
    }

    pub fn call_fn(&mut self, callee: Callee, args: Args, want: Want, span: Span) -> Node {
        let mut given: Vec<Given> = args.receiver.map(Given::Ready).into_iter().collect();
        if !self.spread(args.written, &mut given) {
            return self.failed_here(span);
        }
        let def = callee.def;
        if self.is_drop(def) {
            return self.fail(span, BodyErrorKind::DropCall);
        }
        let depends = self.depends.len();
        let Some((of, later)) = self.instantiate(callee, args.inferred, &given, span) else {
            let generics = self.db.generics(def);
            let known: Vec<u32> = generics.params.iter().filter_map(|param| param.position).collect();
            let others = given.iter().enumerate().filter_map(|(index, given)| match *given {
                Given::Written(expr) if !known.contains(&(index as u32)) => Some(expr),
                _ => None,
            });
            let others: Vec<ExprId> = others.collect();
            let reported = self.failed_already(span);
            let ty = self.db.types.error(reported);
            return self.failed_call(&others, ty, span);
        };
        if self.depends.len() > depends {
            // The whole call is checked in each instance. What it gives is known here only
            // where the function says so for all arguments.
            let ret = self.db.signature(def).ret;
            let varies = self.db.types.has_params(Arg::Ty(ret)) || self.db.types.has_origins(Arg::Ty(ret));
            let ty = if varies { self.void() } else { ret };
            return self.node(Kind::Void, ty, span);
        }
        let subst = self.db.member_subst(def, of.args);
        // What it needs of an argument that the code computes is asked when it runs, and
        // then of all of them.
        if later.is_empty() {
            self.require_all(callee, of, &subst, span);
        }
        let signature = self.db.signature(def);
        let generics = self.db.generics(def);
        if self.knows_type(def, signature.ret, &later, span).is_none() {
            return self.failed_here(span);
        }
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
        // What is expected of an argument that has no parameter
        let mut extra = Want::Nothing;
        if signature.variadic && (given.len() < total) {
            let kind = BodyErrorKind::TooFewArgs { least: total, found: given.len() };
            self.error(span, kind);
        } else if !signature.variadic && (given.len() != total) {
            let kind = BodyErrorKind::ArgCount { expected: total, found: given.len() };
            extra = Want::Hint(self.error_ty(span, kind));
        }
        let hints = self.hints(ret, want, &params);
        let mut is_right = true;
        for (index, given) in runtime.into_iter().enumerate() {
            if let (Given::Written(expr), Some(&param)) = (given, signature.params.get(index))
                && self.knows_type(def, param, &later, self.span(expr)).is_none()
            {
                self.expr(expr, Want::Nothing);
                is_right = false;
                continue;
            }
            let node = match params.get(index) {
                Some(&param) => self.arg(given, param, hints.get(index).copied()),
                None => {
                    let node = match given {
                        Given::Written(expr) => self.expr(expr, extra),
                        Given::Ready(node) => node,
                    };
                    if signature.variadic {
                        self.after.variadic.push(node);
                    }
                    self.passed(node)
                }
            };
            nodes.push(node);
        }
        self.select();
        if !is_right {
            return self.failed_here(span);
        }
        let is_bitcast = self.db.core_path(&["mem", "bitcast"]) == Some(def);
        let node = match later.is_empty() {
            true => self.node(Kind::Call { callee: of, args: nodes }, ret, span),
            false => self.apply(of, later, nodes, ret, span),
        };
        if is_bitcast {
            self.after.bitcasts.push((node, self.in_unsafe));
        }
        self.may_call(def, span);
        node
    }

    /// Reports a call of the function `def` that is not in an `unsafe` block and has to be.
    fn may_call(&mut self, def: DefId, span: Span) {
        let signature = self.db.signature(def);
        if self.in_unsafe || !signature.marks.is_unsafe {
            return;
        }
        // The code of a closure is for the same processors as that around it.
        let missing = signature.needs.without(self.db.target_features(self.def));
        let kind = if signature.needs.is_empty() {
            BodyErrorKind::NeedsUnsafe { what: "a call of an `unsafe` function" }
        } else if missing.is_empty() {
            return;
        } else {
            let features: Vec<String> = missing.names().map(|name| format!("`{name}`")).collect();
            BodyErrorKind::NeedsFeatures {
                name: self.db.name_of(def),
                features: features.join(" and "),
            }
        };
        self.error(span, kind);
    }

    /// What the types of the parameters would be if the result were the type that is
    /// wanted, or the success value of it, which is not certain. They are the error when
    /// that is one.
    fn hints(&mut self, ret: TyId, want: Want, params: &[TyId]) -> Vec<TyId> {
        let Some(want) = want.ty() else { return Vec::new() };
        let success = self.success_of(want);
        if self.is_error(success) {
            return vec![success; params.len()];
        }
        let open = |this: &Self, ty| matches!(this.kind(ty), TyKind::Var { .. });
        if open(self, ret) || open(self, want) || !self.db.types.has_vars(Arg::Ty(ret)) {
            return Vec::new();
        }
        for want in [want, success] {
            let hints = self.probe(|this| {
                let fits = this.unify(ret, want);
                fits.then(|| params.iter().map(|&param| this.resolve(param)).collect())
            });
            if let Some(hints) = hints {
                return hints;
            }
        }
        Vec::new()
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

    /// The parameters that it depends on how many elements the `...t` among `values` stand
    /// for. The tuples are checked before all else, and kept for `tuple_elements`.
    pub fn open_spreads(&mut self, values: &[ExprId]) -> Vec<u32> {
        let parsed = self.parsed.clone();
        let mut on = Vec::new();
        for &value in values {
            let ExprKind::Spread(expr) = parsed.ast[value].kind else { continue };
            let tuple = self.expr(expr, Want::Nothing);
            let tuple = self.peel(tuple, self.span(expr));
            on.extend(match self.body[tuple].kind {
                // What the tuple is depends on them already.
                Kind::Varying(index) => self.body.varying[index as usize].on.clone(),
                _ => self.asked_of(None, self.body[tuple].ty),
            });
            self.tuples.insert(expr, tuple);
        }
        on.sort_unstable();
        on.dedup();
        on
    }

    /// The elements of the tuple `expr`, each read as `t.i` reads it. `None`
    /// when it is not a tuple, which is reported.
    pub fn tuple_elements(&mut self, expr: ExprId) -> Option<Vec<Node>> {
        let span = self.span(expr);
        let tuple = match self.tuples.remove(&expr) {
            Some(tuple) => tuple,
            None => {
                let tuple = self.expr(expr, Want::Nothing);
                self.peel(tuple, span)
            }
        };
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
        let signature = self.db.signature(def);
        if signature.variadic {
            return self.fail(span, BodyErrorKind::VariadicValue);
        }
        let Some((of, later)) = self.instantiate(callee, inferred, &[], span) else {
            return self.failed_here(span);
        };
        if !later.is_empty() {
            return self.fail(span, BodyErrorKind::LaterArgType { name: self.db.name_of(def) });
        }
        let subst = self.db.member_subst(def, of.args);
        self.require_all(callee, of, &subst, span);
        let of = FnRef { args: self.erase_args(of.args), ..of };
        let ty = self.intern(TyKind::FnDef { def, args: of.args });
        self.node(Kind::Fn(of), ty, span)
    }

    // ---------------------------------------------------------------------
    // Values

    /// A call of the value `callee`: a function value, a closure, or anything
    /// that implements a call trait.
    fn call_value(&mut self, callee: Node, args: Args, want: Want, span: Span) -> Node {
        let callee_span = self.body[callee].span;
        let mut callee = self.peel(callee, callee_span);
        // A `*own` is called as what it points at is (spec 10.14.4).
        while let TyKind::Own(_) = self.kind_of(callee) {
            let place = self.deref_of(callee);
            callee = self.peel(place, callee_span);
        }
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
            TyKind::Error(_) => self.failed_call(args.written, ty, span),
            TyKind::Fn { .. } | TyKind::FnDef { .. } => {
                let (params, ret, needs_unsafe) = match kind {
                    TyKind::FnDef { def, args } => {
                        self.may_call(def, span);
                        let (params, ret) = closures::declared(self.db, self.env, def, args);
                        (params, ret, None)
                    }
                    TyKind::Fn { marks, params, ret } if marks.abi.is_some() => {
                        (params, ret, Some("a call of a value of an `extern` function type"))
                    }
                    TyKind::Fn { marks, params, ret } => {
                        (params, ret, marks.is_unsafe.then_some("a call of an `unsafe` function"))
                    }
                    _ => unreachable!("it is a function"),
                };
                if !self.in_unsafe
                    && let Some(what) = needs_unsafe
                {
                    self.error(span, BodyErrorKind::NeedsUnsafe { what });
                }
                // Each call has origins of its own for the parameters.
                let mut params = self.db.types.list(params).to_vec();
                for param in &mut params {
                    *param = self.db.types.erase(*param);
                }
                let ret = self.db.types.erase(ret);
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
            if self.may_implement(ty, def) || self.listed(ty, def).is_some() {
                return Some((kind, def));
            }
        }
        None
    }

    /// The arguments with which the trait object `ty` lists `def`, itself or
    /// through another trait. It is called through its vtable then, though it
    /// need not implement the whole trait (spec 8.3.5). `None` when it lists the
    /// trait more than once, and what is asked must tell which.
    fn listed(&mut self, ty: TyId, def: DefId) -> Option<List<Arg>> {
        let TyKind::Any { traits, .. } = self.kind(ty) else { return None };
        let bounds = traits::elaborate(self.db, self.env, traits, ty);
        let mut all: Vec<List<Arg>> = Vec::new();
        for bound in bounds.into_iter().filter(|bound| bound.def == def) {
            let args = self.db.types.called(bound).args;
            if !all.contains(&args) {
                all.push(args);
            }
        }
        match all[..] {
            [args] => Some(args),
            _ => None,
        }
    }

    fn call_through_trait(&mut self, callee: Node, ty: TyId, args: Args, want: Want, span: Span) -> Node {
        let Some((kind, def)) = self.call_trait(ty) else {
            let failed = match self.lost_bound(ty) {
                Some(reported) => self.db.types.error(reported),
                None => {
                    let ty = self.show(ty);
                    self.error_ty(self.body[callee].span, BodyErrorKind::NotCallable { ty })
                }
            };
            return self.failed_call(args.written, failed, span);
        };
        let tuple = self.fresh();
        let trait_args = self.db.types.list_of(&[Arg::Ty(tuple)]);
        match self.listed(ty, def) {
            Some(args) => {
                self.unify_args(trait_args, args);
            }
            None => self.implements(ty, def, trait_args, span),
        }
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
                if !self.unify_args(trait_args, own) {
                    // What the trait takes is not a list of arguments.
                    self.implements(ty, def, own, span);
                }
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

    /// `NAME.with(f)`, which calls `f` with a reference to the thread's own
    /// `NAME` (spec 10.24.7).
    fn with_local(&mut self, def: DefId, args: &[ExprId], span: Span) -> Node {
        let &[f] = args else {
            return self.fail(span, BodyErrorKind::ArgCount { expected: 1, found: args.len() });
        };
        let ConstKind::Value { ty, .. } = self.db.const_item(def).kind else {
            return self.failed_here(span);
        };
        let ty = self.db.types.erase(ty);
        let place = self.node(Kind::Static(def), ty, span);
        let given = self.borrow(false, place);
        let Ok(call_once) = self.core_trait("CallOnce") else { return self.failed_here(span) };
        let params = self.db.types.list_of(&[self.body[given].ty]);
        let trait_args = traits::call_args(self.db, params);
        let of = self.fresh();
        let given_at = self.span(f);
        let at = std::mem::replace(&mut self.at, given_at);
        self.implements(of, call_once, trait_args, self.at);
        let ret = self.assoc(of, call_once, trait_args, "Output");
        self.at = at;
        let f = self.expr(f, Want::Hint(of));
        let callee = self.coerce(f, of);
        self.select();
        let kind = Some(CallKind::CallOnce);
        self.node(Kind::CallTrait { callee, kind, args: vec![given] }, ret, span)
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
            return self.failed_call(args.written, ty, span);
        }
        let mut place = first;
        let mut tried = Vec::new();
        self.hidden = false;
        for _ in 0..=DEREFS {
            let ty = self.shallow(self.body[place].ty);
            let found = match self.find_method(place, name) {
                Ok(found) => found,
                Err(reported) => {
                    let ty = self.db.types.error(reported);
                    return self.failed_call(args.written, ty, span);
                }
            };
            if let Some((found, place)) = found {
                return self.call_method(found, place, args, want, span);
            }
            tried.push(ty);
            if let TyKind::Any { .. } = self.db.types.kind(ty)
                && let Some(node) = self.object_method(place, name, args, span)
            {
                return node;
            }
            let target = match (args.in_chain, self.db.types.kind(ty)) {
                (true, kind) if !matches!(kind, TyKind::Own(_)) => None,
                _ => self.target(place),
            };
            match target {
                Some(target) => {
                    let known = self.known(self.body[target].ty, at);
                    if self.is_error(known) {
                        return self.failed_call(args.written, known, span);
                    }
                    place = self.peel(target, at);
                }
                None => break,
            }
        }
        if let Some(reported) = self.lost_bound(ty) {
            let ty = self.db.types.error(reported);
            return self.failed_call(args.written, ty, span);
        }
        let text = self.db.text(name.name).to_string();
        let kind = if self.hidden {
            BodyErrorKind::PrivateMethod { name: text }
        } else {
            let free = self.res.method_fns.get(&callee).copied();
            let hint = if self.part(ty, Field::Named(name.name)).is_some() {
                format!("; the field is called as `(x.{text})(...)`")
            } else if free.is_some_and(|def| self.accepts(def, ty)) {
                format!("; the function `{text}` takes it as an argument, as in `{text}(x)`")
            } else if let Some(def) = self.trait_unused(&tried, name.name) {
                let of = self.db.name_of(def);
                format!("; it is in the trait `{of}`, which has to be named with `use`")
            } else {
                String::new()
            };
            BodyErrorKind::NoMethod { ty: self.show(ty), name: text, hint }
        };
        let failed = self.error_ty(name.span, kind);
        self.failed_call(args.written, failed, span)
    }

    /// The method `name` of `place`, and the place it is called on: that of a pattern type
    /// may be one of the type that it is on, which sees a value of that type (spec 5.10.10).
    fn find_method(&mut self, place: Node, name: Ident) -> Result<Option<(Callee, Node)>, Reported> {
        let ty = self.shallow(self.body[place].ty);
        if let Some(found) = self.find(ty, name.name, true, name.span)? {
            return Ok(Some((self.callee_of(found, ty), place)));
        }
        let TyKind::Pattern { base, .. } = self.db.types.kind(ty) else { return Ok(None) };
        let Some(found) = self.find(base, name.name, true, name.span)? else { return Ok(None) };
        let callee = self.callee_of(found, base);
        let first = self.db.signature(callee.def).params.first().copied();
        let place = match first.map(|first| self.db.types.kind(first)) {
            Some(TyKind::Ref { mutable: true, .. }) => {
                let kind = BodyErrorKind::PatternMethod {
                    name: self.db.text(name.name).to_string(),
                    ty: self.show(ty),
                    base: self.show(base),
                };
                return Err(self.error(name.span, kind));
            }
            Some(TyKind::Ref { .. }) => {
                let own = self.borrow(false, place);
                let seen = self.reference(false, base);
                let seen = self.coerced(Coercion::Pattern, own, seen);
                self.deref_of(seen)
            }
            _ => self.plain(place),
        };
        Ok(Some((callee, place)))
    }

    /// The trait with a method `name` that one of `tys` implements, among those of this
    /// package and of the packages it depends on.
    fn trait_unused(&mut self, tys: &[TyId], name: Symbol) -> Option<DefId> {
        let package = self.db.def(self.def).package;
        for package in self.db.packages_of(package) {
            for &def in &self.db.package_items(package).defs {
                let Def { kind, vis, .. } = *self.db.def(def);
                if (kind != DefKind::Trait)
                    || !self.db.visible(vis, self.def)
                    || !self.db.param_shapes(def).is_empty()
                    || self.db.member(def, name, DefKind::Fn).is_none()
                {
                    continue;
                }
                let has = |&ty: &TyId| traits::solve(self.db, self.env, def, List::EMPTY, ty) != Answer::No;
                if tys.iter().any(has) {
                    return Some(def);
                }
            }
        }
        None
    }

    /// A call of something with the error `ty`. Its arguments are checked for
    /// mistakes of their own.
    fn failed_call(&mut self, args: &[ExprId], ty: TyId, span: Span) -> Node {
        for &arg in args {
            if !matches!(self.parsed.ast[arg].kind, ExprKind::Spread(_)) {
                self.expr(arg, Want::Hint(ty));
            }
        }
        self.node(Kind::Error, ty, span)
    }

    /// The error that may be why `ty` lacks something: a parameter with a bound
    /// that is not found.
    fn lost_bound(&self, ty: TyId) -> Option<Reported> {
        match self.kind(ty) {
            TyKind::Param(_) => Reported::earlier(&self.res.diagnostics),
            _ => None,
        }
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
            return self.fail(span, BodyErrorKind::NoReceiver { name: self.db.name_of(callee.def) });
        };
        let mut layers = Vec::new();
        let mut ty = first;
        while let TyKind::Ref { mutable, to, .. } = self.db.types.kind(ty) {
            layers.push(mutable);
            ty = to;
        }
        let mut place = place;
        while let TyKind::Own(to) = self.db.types.kind(ty)
            && let Kind::Deref(node) = self.body[place].kind
            && let TyKind::Own(_) = self.kind_of(node)
        {
            // It takes the `*own` that the place was reached through.
            place = node;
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
        let is_look = matches!(self.db.text(name.name), "cast" | "typeid");
        if is_look && !self.tells_its_type(place) {
            let ty = self.show(self.body[place].ty);
            return Some(self.fail(span, BodyErrorKind::ObjectHides { ty }));
        }
        match (self.db.text(name.name), args.written) {
            ("cast", &[to]) => {
                let at = self.span(to);
                let to = self.lower(|lower| lower.value_ty(to));
                let to = self.db.types.erase(to);
                self.looks_at(to, at);
                let to = self.reference(mutable, to);
                let ty = self.optional(to);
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

    /// Whether the trait object `place` has `Reflect` among its traits and those that they
    /// require. That every type implements it says nothing: only what is listed was asked of
    /// the type that the object hides.
    fn tells_its_type(&mut self, place: Node) -> bool {
        let ty = self.body[place].ty;
        let TyKind::Any { traits, .. } = self.kind_of(place) else {
            unreachable!("only a trait object has these methods");
        };
        let all = traits::elaborate(self.db, self.env, traits, ty);
        all.iter().any(|own| self.db.core_name(own.def) == Some("Reflect"))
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
        let ty = self.body[base].ty;
        let inner = match self.outcome(ty) {
            Some(outcome) if outcome.error.is_none() => outcome.value,
            _ if self.is_error(ty) => return self.node(Kind::Error, ty, span),
            _ => {
                let ty = self.show(ty);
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
                    inferred: inferred.map(|inferred| parsed.ast.list(inferred)),
                    in_chain: true,
                    ..Args::of(parsed.ast.list(args))
                };
                self.method(callee, value, name, args, want.hint(), span)
            }
            (Some(_), FieldName::Index { .. }) => return self.failed_here(span),
        };
        let ty = self.body[body].ty;
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        let ty = self.optional(ty);
        self.node(Kind::OptChain { base, body }, ty, span)
    }
}
