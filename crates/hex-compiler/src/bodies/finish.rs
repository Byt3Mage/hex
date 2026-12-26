//! What is done once the tree is built: what had to wait for a type is
//! checked, every type is put in, and then the checks that need them all are
//! made.

use std::rc::Rc;

use hex_syntax::{
    fx::{HashMap, HashSet},
    list::List,
    span::Span,
    stack,
};

use super::{
    BodyErrorKind, BodyWarningKind, Checker, DeferredKind, Number, Unsafe, Written,
    comptime::within,
    pats::show_number,
    places::Part,
    tree::{FnRef, Kind, Node},
};
use crate::{
    resolve::{DefId, DefKind},
    types::{
        closures::CallKind,
        ffi, impls, kinds, sized,
        traits::{self, Answer},
        ty::{Arg, Fold, Origin, TyId, TyKind, Types, ValueId, VarClass, fold_kind},
        value::Value,
        values,
    },
};

/// Where a place that is changed cannot be.
enum Fixed {
    Name(String),
    Shared,
    Constant(&'static str),
    NotAPlace,
}

impl Checker<'_> {
    pub fn finish(&mut self) {
        self.check_deferred();
        for ty in self.open_numbers() {
            self.settle_number(ty);
        }
        self.select();
        // The parameters of a closure that nothing calls may be numbers.
        for ty in self.open_numbers() {
            self.settle_number(ty);
        }
        self.close_results();
        self.select();
        self.put_types_in();
        self.capture_all();
        self.select_again();
        for goal in self.take_goals() {
            self.stuck(&goal);
        }
        self.check_numbers();
        self.check_casts();
        self.check_changed();
        self.check_taken_apart();
        self.check_unsafe();
        self.check_foreign();
        self.check_thrown();
        self.check_preds();
        self.check_values();
        self.check_comptime();
        self.check_matches();
        self.once_each();
    }

    /// Checks each closure and literal that had to wait, the first whose types
    /// are known first (spec 7.2.3).
    fn check_deferred(&mut self) {
        self.select();
        while !self.deferred.is_empty() {
            let is_ready = |this: &Self, kind: DeferredKind| match kind {
                DeferredKind::Literal { node, .. } => !matches!(this.kind_of(node), TyKind::Var { .. }),
                DeferredKind::Closure { index } => {
                    let id = this.body.closures[index as usize].id;
                    let params = this.db.types.list(this.db.closures[id.0 as usize].params);
                    let is_open = |&ty: &TyId| matches!(this.kind(ty), TyKind::Var { class: VarClass::Any, .. });
                    !params.iter().any(is_open)
                }
            };
            let ready = self.deferred.iter().position(|item| is_ready(self, item.kind));
            let item = self.deferred.remove(ready.unwrap_or(0));
            let scopes = std::mem::replace(&mut self.scopes, item.scopes);
            let was_unsafe = std::mem::replace(&mut self.in_unsafe, item.in_unsafe);
            match item.kind {
                DeferredKind::Closure { index } => self.close(index),
                DeferredKind::Literal { expr, node } if ready.is_some() => self.fill_literal(expr, node),
                DeferredKind::Literal { node, .. } => {
                    let error = match self.reported() {
                        Some(reported) => self.db.types.error(reported),
                        None => self.error_ty(self.body[node].span, BodyErrorKind::CannotInfer),
                    };
                    self.unify(self.body[node].ty, error);
                }
            }
            self.scopes = scopes;
            self.in_unsafe = was_unsafe;
            self.select();
        }
    }

    /// The result of a closure that never gives one is `never`.
    fn close_results(&mut self) {
        for index in 0..self.body.closures.len() {
            let closure = &self.body.closures[index];
            let ret = self.db.closures[closure.id.0 as usize].ret;
            if let Some(body) = closure.body
                && (self.kind_of(body) == TyKind::Never)
                && matches!(self.kind(ret), TyKind::Var { .. })
            {
                let never = self.never();
                self.unify(ret, never);
            }
        }
    }

    // ---------------------------------------------------------------------
    // Types

    /// Puts every type that was found in the tree. What is still not known is
    /// an error, reported once, where a name is given to it if one is.
    fn put_types_in(&mut self) {
        for index in 0..self.body.locals.len() {
            let local = self.body.locals[index];
            if self.is_skipped(local.name.span) && self.db.types.has_vars(Arg::Ty(local.ty)) {
                self.body.locals[index].ty = self.void();
                continue;
            }
            // One that nothing binds is in a pattern with an error, or is the
            // name of a variant.
            self.body.locals[index].ty = self.closed(local.ty, local.name.span);
        }
        for index in 0..self.body.exprs.len() {
            let span = self.body.exprs[index].span;
            let ty = self.body.exprs[index].ty;
            self.body.exprs[index].ty = self.closed(ty, span);
            let mut kind = std::mem::replace(&mut self.body.exprs[index].kind, Kind::Error);
            match &mut kind {
                Kind::Const(of)
                | Kind::Fn(of)
                | Kind::Call { callee: of, .. }
                | Kind::For { next: of, .. }
                | Kind::AssignOp { method: Some(of), .. }
                | Kind::Range { add: Some(of), .. } => self.close_fn(of, span),
                Kind::Repeat { len, .. } => {
                    if let Arg::Value(value) = self.closed_arg(Arg::Value(*len), span) {
                        *len = value;
                    }
                }
                _ => {}
            }
            self.body.exprs[index].kind = kind;
        }
        for index in 0..self.body.pats.len() {
            let (ty, span) = (self.body.pats[index].ty, self.body.pats[index].span);
            self.body.pats[index].ty = self.closed(ty, span);
        }
        for index in 0..self.body.closures.len() {
            let closure = &self.body.closures[index];
            let (id, span) = (closure.id.0 as usize, self.span(closure.expr));
            let (params, ret) = (self.db.closures[id].params, self.db.closures[id].ret);
            let params: Vec<TyId> = self.db.types.list(params).to_vec();
            let params: Vec<TyId> = params.into_iter().map(|ty| self.closed(ty, span)).collect();
            self.db.closures[id].params = self.db.types.list_of(&params);
            self.db.closures[id].ret = self.closed(ret, span);
        }
        self.db.solver.forget();
        let span = self.db.def_span(self.def);
        for index in 0..self.body.opaques.len() {
            let ty = self.body.opaques[index];
            self.body.opaques[index] = self.closed(ty, span);
        }
        self.body.result = self.closed(self.body.result, span);
        if self.db.types.has_vars(Arg::Ty(self.body.ret)) {
            self.body.ret = self.closed(self.body.ret, span);
        }
        for index in 0..self.body.varying.len() {
            if let Some(Some(ret)) = self.body.varying[index].around {
                self.body.varying[index].around = Some(Some(self.closed(ret, span)));
            }
        }
    }

    /// Whether what `span` declares is not checked here.
    fn is_skipped(&self, span: Span) -> bool {
        self.only_within.is_some_and(|only| !within(span, only)) || self.skipped.iter().any(|&own| within(span, own))
    }

    fn close_fn(&mut self, of: &mut FnRef, span: Span) {
        let args: Vec<Arg> = self.db.types.list(of.args).to_vec();
        let args: Vec<Arg> = args.into_iter().map(|arg| self.closed_arg(arg, span)).collect();
        of.args = self.db.types.list_of(&args);
        for index in 0..self.after.written.len() {
            let (at, def, written) = self.after.written[index];
            if (at, def) == (span, of.def) {
                self.write_origins(of, written);
            }
        }
    }

    /// Puts what is written with origins in the arguments of `of`, where the types
    /// are those that were found.
    fn write_origins(&mut self, of: &mut FnRef, written: Written) {
        let mut args: Vec<Arg> = self.db.types.list(of.args).to_vec();
        let given: Vec<(usize, Arg)> = match (written, self.db.impl_or_trait(of.def)) {
            (Written::Arg(index, arg), _) => vec![(index, arg)],
            (Written::Own(ty), Some(parent)) if self.db.def(parent).kind == DefKind::Impl => {
                let trait_args = List::EMPTY;
                let found = impls::matched(self.db, self.env, parent, ty, trait_args);
                let found = found.and_then(|(found, _)| found).unwrap_or(List::EMPTY);
                self.db.types.list(found).iter().copied().enumerate().collect()
            }
            (Written::Own(ty), _) => vec![(0, Arg::Ty(ty))],
        };
        for (index, arg) in given {
            if self.db.types.erase_arg(arg) == self.db.types.erase_arg(args[index]) {
                args[index] = arg;
            }
        }
        of.args = self.db.types.list_of(&args);
    }

    fn closed(&mut self, ty: TyId, span: Span) -> TyId {
        match self.closed_arg(Arg::Ty(ty), span) {
            Arg::Ty(ty) => ty,
            _ => ty,
        }
    }

    /// `arg` with everything known put in, and the error type for anything
    /// that is not.
    fn closed_arg(&mut self, arg: Arg, span: Span) -> Arg {
        let arg = self.resolve_arg(arg);
        if !self.db.types.has_vars(arg) {
            return arg;
        }
        // An error already reported may be why this is not known.
        let reported = match self.reported() {
            Some(reported) => reported,
            None => self.error(span, BodyErrorKind::CannotInfer),
        };
        let error = self.db.types.error(reported);
        Close {
            types: &mut self.db.types,
            error,
            done: HashMap::default(),
        }
        .fold_arg(arg)
    }

    // ---------------------------------------------------------------------
    // Checks

    fn check_numbers(&mut self) {
        for (node, number) in std::mem::take(&mut self.after.numbers) {
            let ty = self.body[node].ty;
            let fits = match (number, self.db.types.kind(ty)) {
                (_, TyKind::Error(_)) => true,
                (Number::Int(value), _) => values::fits(self.db, value, ty),
                (Number::Float(value), TyKind::Float { bits: 32 }) => !value.is_finite() || (value as f32).is_finite(),
                (Number::Float(_), _) => true,
            };
            if !fits {
                let kind = BodyErrorKind::LiteralRange { value: show_number(number), ty: self.db.show(ty) };
                self.error(self.body[node].span, kind);
            }
        }
        for node in std::mem::take(&mut self.after.negated) {
            let ty = self.body[node].ty;
            let is_unsigned = matches!(
                self.db.types.kind(ty),
                TyKind::Int { signed: false, .. } | TyKind::Size { signed: false }
            );
            if is_unsigned {
                self.error(
                    self.body[node].span,
                    BodyErrorKind::NoUnary { op: "-", ty: self.db.show(ty) },
                );
            }
        }
        for node in std::mem::take(&mut self.after.amounts) {
            let ty = self.body[node].ty;
            if let Some(values::Kind::Int { least, .. }) = values::kind_of(self.db, ty)
                && (least < 0)
            {
                let kind = BodyErrorKind::SignedAmount { ty: self.db.show(ty) };
                self.error(self.body[node].span, kind);
            }
        }
    }

    fn check_casts(&mut self) {
        for node in std::mem::take(&mut self.after.casts) {
            let Kind::Cast(value) = self.body[node].kind else { continue };
            let (from, to) = (self.body[value].ty, self.body[node].ty);
            let has_error = self.db.types.has_error(Arg::Ty(from)) || self.db.types.has_error(Arg::Ty(to));
            if !has_error && !self.casts(from, to) {
                let kind = BodyErrorKind::BadCast { from: self.db.show(from), to: self.db.show(to) };
                self.error(self.body[node].span, kind);
            }
        }
    }

    /// Whether `as` converts `from` to `to` (spec 9.5).
    fn casts(&mut self, from: TyId, to: TyId) -> bool {
        if (from == to) || (self.db.types.kind(from) == TyKind::Never) {
            return true;
        }
        let is_int = |kind| matches!(kind, TyKind::Int { .. } | TyKind::Size { .. });
        let is_float = |kind| matches!(kind, TyKind::Float { .. });
        match (self.db.types.kind(from), self.db.types.kind(to)) {
            (a, b) if (is_int(a) || is_float(a)) && (is_int(b) || is_float(b)) => true,
            (TyKind::Bool | TyKind::Char, b) => is_int(b),
            (TyKind::Int { signed: false, bits: 8 }, TyKind::Char) => true,
            (TyKind::Named { def, .. }, b) if is_int(b) => values::is_all_void(self.db, def),
            (a, TyKind::Named { .. }) if is_int(a) => self.is_open_union(to),
            (TyKind::Raw { to: pointee, .. }, TyKind::Size { signed: false }) => self.is_thin(pointee),
            (TyKind::Ref { mutable, to: own, .. }, TyKind::Raw { mutable: wants, to }) => {
                (own == to) && (mutable || !wants)
            }
            (TyKind::Raw { to: from, .. }, TyKind::Raw { to, .. }) => {
                // What a pointer holds beside the address is kept, or dropped,
                // and never made up.
                let has_length = |this: &Self, ty| matches!(this.db.types.kind(ty), TyKind::Str | TyKind::Slice(_));
                (from == to) || self.is_thin(to) || (has_length(self, from) && has_length(self, to))
            }
            (TyKind::Simd(a, n), TyKind::Simd(b, m)) => (n == m) && self.casts(a, b),
            _ => false,
        }
    }

    /// Whether a pointer to a `ty` is an address alone.
    fn is_thin(&self, ty: TyId) -> bool {
        !kinds::is_unsized(self.db, ty) || kinds::is_foreign(self.db, ty)
    }

    /// Every place that is changed or borrowed `&mut` must be writable (spec
    /// 9.2.4).
    fn check_changed(&mut self) {
        for callee in std::mem::take(&mut self.after.closure_calls) {
            let TyKind::Closure { id, .. } = self.db.types.kind(self.body[callee].ty) else { continue };
            if self.db.closures[id.0 as usize].kind == Some(CallKind::CallMut) {
                self.after.changed.push((callee, false));
            }
        }
        for (place, is_assignment) in std::mem::take(&mut self.after.changed) {
            let Some(fixed) = self.fixed(place, is_assignment) else { continue };
            let kind = match fixed {
                Fixed::Name(name) => BodyErrorKind::NotMutable { name },
                Fixed::Shared => BodyErrorKind::BehindShared,
                Fixed::Constant(what) => BodyErrorKind::Constant { what },
                Fixed::NotAPlace if is_assignment => BodyErrorKind::NotAPlace,
                // A borrow of a value is of a temporary.
                Fixed::NotAPlace => continue,
            };
            self.error(self.body[place].span, kind);
        }
    }

    /// A `&mut` to a part of what is behind a `&mut` needs the way there not to
    /// go through a `&`.
    fn check_taken_apart(&mut self) {
        for place in std::mem::take(&mut self.after.taken_apart) {
            if self.is_behind_shared(place) {
                self.error(self.body[place].span, BodyErrorKind::BehindShared);
            }
        }
    }

    /// Why the place `node` cannot be changed, if it cannot.
    fn fixed(&mut self, node: Node, is_assignment: bool) -> Option<Fixed> {
        stack::deep(|| self.fixed_kind(node, is_assignment))
    }

    fn fixed_kind(&mut self, node: Node, is_assignment: bool) -> Option<Fixed> {
        match self.body[node].kind {
            Kind::Local(local) => {
                let local = self.body.locals[local.index()];
                let first = is_assignment && local.late;
                (!local.mutable && !first).then(|| Fixed::Name(self.db.text(local.name.name).to_string()))
            }
            Kind::Field { base, .. } | Kind::Index { base, .. } | Kind::Slice { base, .. } => self.fixed(base, false),
            Kind::OptValue(base) | Kind::Unwrap(base) => self.fixed(self.body.optional_place(base), false),
            Kind::Deref(base) => match self.db.types.kind(self.body[base].ty) {
                TyKind::Ref { mutable: true, .. } if !self.is_behind_shared(base) => None,
                TyKind::Raw { mutable: true, .. } | TyKind::Error(_) => None,
                // One that is not in a place is a temporary, which may be.
                TyKind::Own(_) if self.body.is_place(base) => self.fixed(base, false),
                TyKind::Own(_) => None,
                _ => Some(Fixed::Shared),
            },
            // Foreign code may change its variables too.
            Kind::Static(def) if self.is_foreign(def) => None,
            Kind::Static(_) => Some(Fixed::Constant("a static")),
            Kind::Const(_) => Some(Fixed::Constant("a constant")),
            Kind::Error => None,
            _ => Some(Fixed::NotAPlace),
        }
    }

    /// Whether the way to the place `node` goes through a `&`.
    pub fn is_behind_shared(&self, node: Node) -> bool {
        let mut node = node;
        loop {
            node = match self.body[node].kind {
                Kind::Field { base, .. } | Kind::Index { base, .. } | Kind::Slice { base, .. } => base,
                Kind::OptValue(base) | Kind::Unwrap(base) => self.body.optional_place(base),
                Kind::Deref(base) => match self.db.types.kind(self.body[base].ty) {
                    TyKind::Ref { mutable: true, .. } | TyKind::Own(_) => base,
                    TyKind::Ref { mutable: false, .. } => return true,
                    _ => return false,
                },
                Kind::Static(def) => return !self.is_foreign(def),
                Kind::Const(_) => return true,
                _ => return false,
            };
        }
    }

    /// A predicate is computed for arguments that depend on no parameter (spec
    /// 7.4.3).
    fn check_preds(&mut self) {
        for (args, what, span) in std::mem::take(&mut self.after.preds) {
            let args = self.resolve_args(args);
            let is_open = |&arg: &Arg| self.db.types.has_params(arg) || self.db.types.has_error(arg);
            if !self.db.types.list(args).iter().any(is_open) {
                self.error(span, BodyErrorKind::NotYet { what: format!("where {what}") });
            }
        }
    }

    fn check_unsafe(&mut self) {
        for (node, what) in std::mem::take(&mut self.after.unsafe_places) {
            let what = match what {
                Unsafe::Deref => "a dereference of a raw pointer",
                Unsafe::ForeignStatic => "a foreign variable",
                Unsafe::RawField => {
                    let Kind::Field { base, .. } = self.body[node].kind else { continue };
                    let fields = self.parts(self.body[base].ty).map_or(Vec::new(), |parts| parts.fields);
                    let is_bits =
                        |part: Part| self.db.types.has_error(Arg::Ty(part.ty)) || self.is_core(part.ty, "Bits");
                    if fields.into_iter().all(is_bits) {
                        // What is there may still be no value to move out.
                        self.after.raw_fields.insert(node);
                        continue;
                    }
                    "reading or borrowing a field of a raw union whose fields are not all `Bits`"
                }
            };
            self.error(self.body[node].span, BodyErrorKind::NeedsUnsafe { what });
        }
        for node in std::mem::take(&mut self.after.bitcasts) {
            let Kind::Call { ref args, .. } = self.body[node].kind else { continue };
            let from = args.first().map(|&arg| self.body[arg].ty);
            let is_bits = self.is_core(self.body[node].ty, "Bits");
            if from.is_some_and(|from| !is_bits || !self.is_core(from, "Bits")) {
                let what = "`@bitcast` between types that are not both `Bits`";
                self.error(self.body[node].span, BodyErrorKind::NeedsUnsafe { what });
            }
        }
        for (id, span) in std::mem::take(&mut self.after.fn_values) {
            let captures = self.db.closures[id.0 as usize].captures.as_ref();
            if captures.is_some_and(|captures| !captures.is_empty()) {
                self.error(span, BodyErrorKind::CapturesInFn);
            }
        }
    }

    /// What C takes in place of a `...` (spec 10.22.16), and what a register
    /// holds (14.8.5).
    fn check_foreign(&mut self) {
        for node in std::mem::take(&mut self.after.variadic) {
            let ty = self.body[node].ty;
            let fits = match self.db.types.kind(ty) {
                TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Float { .. } | TyKind::Bool => true,
                TyKind::Ref { .. } | TyKind::Raw { .. } | TyKind::Fn { .. } | TyKind::Named { .. } => {
                    self.is_pointer(ty) && ffi::is_safe(self.db, self.env, ty)
                }
                TyKind::Error(_) | TyKind::Never => true,
                _ => false,
            };
            if !fits {
                let ty = self.db.show(ty);
                self.error(self.body[node].span, BodyErrorKind::VariadicArg { ty });
            }
        }
        for node in std::mem::take(&mut self.after.registers) {
            let ty = self.body[node].ty;
            let fits = match self.db.types.kind(ty) {
                TyKind::Float { .. } | TyKind::Error(_) | TyKind::Never => true,
                TyKind::Ref { to, .. } | TyKind::Raw { to, .. } => self.is_thin(to),
                _ => values::kind_of(self.db, ty).is_some(),
            };
            if !fits {
                let ty = self.db.show(ty);
                self.error(self.body[node].span, BodyErrorKind::RegisterValue { ty });
            }
        }
    }

    /// Whether `ty` is a pointer, or a `?` of one.
    fn is_pointer(&self, ty: TyId) -> bool {
        let of = match self.outcome(ty) {
            Some(outcome) if outcome.error.is_none() => outcome.value,
            _ => ty,
        };
        matches!(
            self.db.types.kind(of),
            TyKind::Ref { .. } | TyKind::Raw { .. } | TyKind::Fn { .. }
        )
    }

    /// Warns of a value that a statement throws away though its type says that
    /// it must be used (spec 4.6.25).
    fn check_thrown(&mut self) {
        for node in std::mem::take(&mut self.after.thrown) {
            let ty = self.body[node].ty;
            if let TyKind::Named { def, .. } = self.db.types.kind(ty)
                && self.db.has_attr(def, "must_use")
            {
                let kind = BodyWarningKind::ThrownAway { ty: self.db.show(ty) };
                self.warn(self.body[node].span, kind);
            }
        }
    }

    /// No value is of a type with no fixed size (spec 5.2.15), and no type that
    /// was found holds a value it cannot.
    fn check_values(&mut self) {
        for index in 0..self.body.locals.len() {
            let local = self.body.locals[index];
            self.has_size(local.ty, true, local.name.span);
        }
        for index in 0..self.body.exprs.len() {
            let mut taken: Vec<Node> = Vec::new();
            match &self.body.exprs[index].kind {
                Kind::Call { args, .. }
                | Kind::CallValue { args, .. }
                | Kind::CallTrait { args, .. }
                | Kind::Array(args) => taken.extend(args),
                Kind::Struct(fields) | Kind::Update { fields, .. } => {
                    taken.extend(fields.iter().map(|&(_, node)| node));
                }
                Kind::Block { tail, .. } => taken.extend(tail),
                Kind::Return(value) | Kind::Break { value, .. } => taken.extend(value),
                Kind::Union { payload, .. } => taken.extend(payload),
                Kind::Assign { value, .. } => taken.push(*value),
                Kind::Coerce { value, .. } => taken.push(*value),
                _ => {}
            }
            let before = self.body.diagnostics.len();
            for node in taken {
                let ty = self.body[node].ty;
                if self.has_size(ty, true, self.body[node].span)
                    && self.after.raw_fields.contains(&node)
                    && !self.is_copy(ty)
                {
                    let what = "moving a value out of a raw union";
                    self.error(self.body[node].span, BodyErrorKind::NeedsUnsafe { what });
                }
            }
            let (ty, span) = (self.body.exprs[index].ty, self.body.exprs[index].span);
            if self.has_size(ty, false, span)
                && (self.body.diagnostics.len() == before)
                && let Kind::Call { callee, .. } | Kind::Fn(callee) | Kind::Const(callee) = self.body.exprs[index].kind
            {
                self.args_have_sizes(callee, span);
            }
            if matches!(
                self.db.types.kind(ty),
                TyKind::Array(..) | TyKind::Simd(..) | TyKind::Named { .. }
            ) && let Some(error) = values::misplaced(self.db, ty)
            {
                let what = error.to_string();
                self.error(span, BodyErrorKind::Misplaced { what });
            }
        }
    }

    /// Whether each type that `ty` holds by value has a size, and `ty` itself when
    /// `is_value`. The first without one is reported.
    fn has_size(&mut self, ty: TyId, is_value: bool, span: Span) -> bool {
        if self.after.sized.contains(&(ty, is_value)) || self.db.sized.contains(&ty) {
            return true;
        }
        let Some(part) = sized::missing(self.db, self.env, ty, is_value) else {
            if is_value && !self.db.types.is_open(Arg::Ty(ty)) {
                self.db.sized.insert(ty);
            }
            self.after.sized.insert((ty, is_value));
            return true;
        };
        let shown = self.db.show(part);
        if kinds::is_unsized(self.db, part) {
            self.error(span, BodyErrorKind::UnsizedValue { ty: shown });
        } else if self.after.unsized_params.insert(part) {
            self.error(span, BodyErrorKind::MaybeUnsized { part: shown });
        }
        false
    }

    /// The types that `callee` is given have a size where its declaration holds a value
    /// of them (spec 5.2.16). What a bound asks for is checked with the bounds.
    fn args_have_sizes(&mut self, callee: FnRef, span: Span) {
        if !self.after.sized_calls.insert(callee) {
            return;
        }
        let Some(sized) = self.db.core_def("Sized") else { return };
        let is_reported = |this: &Self| this.body.diagnostics.iter().any(|error| error.span == span);
        let parent = self.db.impl_or_trait(callee.def).filter(|&parent| parent != callee.def);
        let mut needs: Vec<TyId> = Vec::new();
        for def in [Some(callee.def), parent].into_iter().flatten() {
            needs.extend(sized::declared_in(self.db, def).iter().flat_map(|known| known.iter()));
        }
        if needs.is_empty() || is_reported(self) {
            return;
        }
        let subst = self.db.member_subst(callee.def, callee.args);
        for need in needs {
            let ty = subst.ty(self.db, self.env, need);
            if self.after.unsized_params.contains(&ty) {
                continue;
            }
            if traits::solve(self.db, self.env, sized, List::EMPTY, ty) == Answer::No {
                let (param, ty) = (self.db.show(need), self.db.show(ty));
                let owner = self.db.name_of(callee.def);
                self.error(span, BodyErrorKind::ArgUnsized { owner, param, ty });
                return;
            }
        }
    }

    /// A `comptime` expression names only the locals declared in it (spec 7.5.2).
    /// One inside another changes nothing.
    fn check_comptime(&mut self) {
        let mut inside: HashSet<Node> = HashSet::default();
        for index in (0..self.body.exprs.len()).rev() {
            let Kind::Comptime(value) = self.body.exprs[index].kind else { continue };
            if inside.contains(&Node(index as u32)) {
                continue;
            }
            let around = self.body.exprs[index].span;
            self.each_name_within(value, around, &mut inside);
        }
    }

    /// `root`, which is computed at compile time, names only the locals declared in
    /// `around`.
    pub fn names_only_within(&mut self, root: Node, around: Span) {
        self.each_name_within(root, around, &mut HashSet::default());
    }

    /// Adds each `comptime` expression in `root` to `inside`.
    fn each_name_within(&mut self, root: Node, around: Span, inside: &mut HashSet<Node>) {
        let mut left = vec![root];
        while let Some(node) = left.pop() {
            match self.body[node].kind {
                Kind::Local(local) => {
                    let name = self.body.locals[local.index()].name;
                    if !within(name.span, around) {
                        let name = self.db.text(name.name).to_string();
                        self.error(self.body[node].span, BodyErrorKind::RunTimeName { name });
                    }
                }
                Kind::Closure(index) => left.extend(self.body.closures[index as usize].body),
                Kind::Comptime(_) => {
                    inside.insert(node);
                }
                _ => {}
            }
            self.body[node].kind.each_child(&mut |child| left.push(child));
        }
    }

    /// Reports each error once, in the order of the source.
    fn once_each(&mut self) {
        let mut seen = HashSet::default();
        let errors = &mut self.body.diagnostics;
        errors.retain(|error| seen.insert((error.span, error.kind.to_string())));
        errors.sort_by_key(|error| (error.span.start, error.span.end));
    }

    /// `ty` with the type that this body chooses in place of each `some(...)`
    /// of its own result.
    pub fn open_opaques(&mut self, ty: TyId) -> TyId {
        let opaques = Rc::from(self.body.opaques.as_slice());
        Open { types: &mut self.db.types, def: self.def, opaques }.fold_ty(ty)
    }
}

/// Puts the error type in place of each unknown type.
struct Close<'t> {
    types: &'t mut Types,
    error: TyId,
    done: HashMap<TyId, TyId>,
}

impl Fold for Close<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.types.has_vars(Arg::Ty(ty)) {
            return ty;
        }
        let kind = self.types.kind(ty);
        if matches!(kind, TyKind::Var { .. }) {
            return self.error;
        }
        if let Some(&done) = self.done.get(&ty) {
            return done;
        }
        let kind = fold_kind(self, kind);
        let done = self.types.intern(kind);
        self.done.insert(ty, done);
        done
    }

    fn fold_value(&mut self, value: ValueId) -> ValueId {
        match self.types.value(value).has_var() {
            true => self.types.intern_value(Value::constant(0)),
            false => value,
        }
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        origin
    }
}

/// Puts the types that the body of `def` chooses in place of its opaque ones.
struct Open<'t> {
    types: &'t mut Types,
    def: DefId,
    opaques: Rc<[TyId]>,
}

impl Fold for Open<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        let kind = self.types.kind(ty);
        if let TyKind::Opaque { def, index, .. } = kind
            && (def == self.def)
            && let Some(&chosen) = self.opaques.get(index as usize)
        {
            return chosen;
        }
        let kind = fold_kind(self, kind);
        self.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        origin
    }
}
