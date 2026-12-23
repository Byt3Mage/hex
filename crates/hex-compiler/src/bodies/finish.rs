//! What is done once the tree is built: what had to wait for a type is
//! checked, every type is put in, and then the checks that need them all are
//! made.

use std::rc::Rc;

use hex_syntax::{
    fx::{HashMap, HashSet},
    span::Span,
    stack,
};

use super::{
    BodyErrorKind, Checker, DeferredKind, Number,
    pats::show_number,
    tree::{FnRef, Kind, Node, PatKind},
};
use crate::{
    resolve::DefId,
    types::{
        closures::CallKind,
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
        self.check_preds();
        self.check_values();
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
                Kind::Const(of) | Kind::Fn(of) | Kind::Call { callee: of, .. } | Kind::For { next: of, .. } => {
                    self.close_fn(of, span);
                }
                Kind::AssignOp { method: Some(of), .. } | Kind::Catch { branch: of, .. } => self.close_fn(of, span),
                Kind::Try { branch, from_residual, .. } => {
                    self.close_fn(branch, span);
                    self.close_fn(from_residual, span);
                }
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
            if let PatKind::Const(mut of) = self.body.pats[index].kind {
                self.close_fn(&mut of, span);
                self.body.pats[index].kind = PatKind::Const(of);
            }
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
        if self.db.types.has_vars(Arg::Ty(self.body.ret)) {
            self.body.ret = self.closed(self.body.ret, span);
        }
    }

    fn close_fn(&mut self, of: &mut FnRef, span: Span) {
        let args: Vec<Arg> = self.db.types.list(of.args).to_vec();
        let args: Vec<Arg> = args.into_iter().map(|arg| self.closed_arg(arg, span)).collect();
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
            (TyKind::Raw { to: pointee, .. }, TyKind::Size { signed: false }) => !is_unsized(&self.db.types, pointee),
            (TyKind::Ref { mutable, to: own, .. }, TyKind::Raw { mutable: wants, to }) => {
                (own == to) && (mutable || !wants)
            }
            (TyKind::Raw { mutable, .. }, TyKind::Raw { mutable: wants, .. }) => mutable || !wants,
            (TyKind::Simd(a, n), TyKind::Simd(b, m)) => (n == m) && self.casts(a, b),
            _ => false,
        }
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
                _ => Some(Fixed::Shared),
            },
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
                    TyKind::Ref { mutable: true, .. } => base,
                    TyKind::Ref { mutable: false, .. } => return true,
                    _ => return false,
                },
                Kind::Static(_) | Kind::Const(_) => return true,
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
        for node in std::mem::take(&mut self.after.raw_reads) {
            let ty = self.body[node].ty;
            if !self.db.types.has_error(Arg::Ty(ty)) && !self.is_core(ty, "Bits") {
                let what = "reading or borrowing a field of a raw union whose type is not `Bits`";
                self.error(self.body[node].span, BodyErrorKind::NeedsUnsafe { what });
            }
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

    /// No value is of a type with no fixed size (spec 5.2.15), and no type that
    /// was found holds a value it cannot.
    fn check_values(&mut self) {
        for index in 0..self.body.locals.len() {
            let local = self.body.locals[index];
            if is_unsized(&self.db.types, local.ty) {
                let ty = self.db.show(local.ty);
                self.error(local.name.span, BodyErrorKind::UnsizedValue { ty });
            }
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
                Kind::Assign { value, .. } | Kind::Unwrap(value) => taken.push(*value),
                _ => {}
            }
            for node in taken {
                let ty = self.body[node].ty;
                if is_unsized(&self.db.types, ty) {
                    let ty = self.db.show(ty);
                    self.error(self.body[node].span, BodyErrorKind::UnsizedValue { ty });
                }
            }
            let ty = self.body.exprs[index].ty;
            if matches!(
                self.db.types.kind(ty),
                TyKind::Array(..) | TyKind::Simd(..) | TyKind::Named { .. }
            ) && let Some(error) = values::misplaced(self.db, ty)
            {
                let what = error.to_string();
                self.error(self.body.exprs[index].span, BodyErrorKind::Misplaced { what });
            }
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

/// Whether the size of the values of `ty` is not known (spec 5.2.15).
fn is_unsized(types: &Types, ty: TyId) -> bool {
    matches!(
        types.kind(ty),
        TyKind::Str | TyKind::Slice(_) | TyKind::Any { .. } | TyKind::View { .. }
    )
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
