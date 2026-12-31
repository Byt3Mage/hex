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
    BodyErrorKind, BodyWarningKind, Checker, FixedValue, Number, Unsafe, Written,
    asm::Bound,
    comptime::within,
    pats::show_number,
    places::Part,
    tree::{AskedTrait, Coercion, FnRef, Kind, Later, Node},
};
use crate::{
    asm::{Bank, Isa, Reg},
    resolve::{DefId, DefKind},
    target::Arch,
    types::{
        check as declarations,
        closures::CallKind,
        ffi, impls,
        items::Notes,
        kinds,
        layout::{self, Extent},
        sized,
        subst::Fit,
        traits,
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
        self.close_varying();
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
        self.check_written();
        self.keep_asked();
        self.check_fixed_values();
        self.check_values();
        self.check_run_time();
        self.check_comptime();
        self.check_matches();
        self.once_each();
    }

    /// Checks each closure that had to wait, the first whose types are known
    /// first (spec 7.2.3).
    fn check_deferred(&mut self) {
        self.select();
        while !self.deferred.is_empty() {
            let is_ready = |this: &Self, index: u32| {
                let id = this.body.closures[index as usize].id;
                let params = this.db.types.list(this.db.closures[id.0 as usize].params);
                let is_open = |&ty: &TyId| matches!(this.kind(ty), TyKind::Var { class: VarClass::Any, .. });
                !params.iter().any(is_open)
            };
            let ready = self.deferred.iter().position(|item| is_ready(self, item.closure));
            let item = self.deferred.remove(ready.unwrap_or(0));
            let scopes = std::mem::replace(&mut self.scopes, item.scopes);
            let was_unsafe = std::mem::replace(&mut self.in_unsafe, item.in_unsafe);
            let in_comptime = std::mem::replace(&mut self.in_comptime, item.in_comptime);
            let names = std::mem::replace(&mut self.names, item.names);
            self.close(item.closure);
            self.scopes = scopes;
            self.in_unsafe = was_unsafe;
            self.in_comptime = in_comptime;
            self.names = names;
            self.select();
        }
    }

    /// The result of a closure that never gives one is `never`, when nothing else says
    /// what it is, and what is said otherwise.
    fn close_results(&mut self) {
        for index in 0..self.body.closures.len() {
            let closure = &self.body.closures[index];
            let ret = self.db.closures[closure.id.0 as usize].ret;
            let Some(body) = closure.body.filter(|&body| self.kind_of(body) == TyKind::Never) else { continue };
            match self.kind(ret) {
                TyKind::Never => {}
                TyKind::Var { class: VarClass::Any, .. } => {
                    let never = self.never();
                    self.unify(ret, never);
                }
                _ => {
                    let body = self.coerced(Coercion::Never, body, ret);
                    self.body.closures[index].body = Some(body);
                }
            }
        }
    }

    /// What is decided for each set of arguments is `void` where nothing tells which
    /// type is expected of it (spec 7.5.3).
    fn close_varying(&mut self) {
        for index in 0..self.body.varying.len() {
            let ty = self.body[self.body.varying[index].node].ty;
            if matches!(self.kind(ty), TyKind::Var { class: VarClass::Any, .. }) {
                let void = self.void();
                self.unify(ty, void);
                self.body.varying[index].is_expected = false;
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
            // What `@typeof` gives may be unknown where it is written.
            self.body.locals[index].declared = local.declared.map(|ty| self.closed(ty, local.name.span));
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
                Kind::Type(ty)
                | Kind::TypeInfo { ty, .. }
                | Kind::Offset { ty, .. }
                | Kind::Stated { written: ty, .. } => *ty = self.closed(*ty, span),
                Kind::Later { what: Later::Apply { of, .. }, .. } => self.close_fn(of, span),
                Kind::Asm { widths, .. } => widths.iter_mut().for_each(|ty| *ty = self.closed(*ty, span)),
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
            // In a set that names a parameter, only what is there for every argument is known.
            let is_known = match (number, self.db.types.kind(ty)) {
                (Number::Int(value), TyKind::Pattern { set, .. }) => self.db.types.holds(set, value).is_some(),
                _ => true,
            };
            if !fits || !is_known {
                let value = match self.body[node].kind {
                    Kind::Char(value) => format!("{value:?}"),
                    _ => show_number(number),
                };
                let ty = self.db.show(ty);
                let kind = match is_known {
                    true => BodyErrorKind::LiteralRange { value, ty },
                    false => BodyErrorKind::LiteralUnknown { value, ty },
                };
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
                let are_ints = self.is_integer(from) && self.is_integer(to);
                let is_pattern = matches!(self.db.types.kind(to), TyKind::Pattern { .. });
                let (from, to) = (self.db.show(from), self.db.show(to));
                let kind = match are_ints {
                    _ if is_pattern => BodyErrorKind::PatternCast { ty: to },
                    true => BodyErrorKind::GenericCast { from, to },
                    false => BodyErrorKind::BadCast { from, to },
                };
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
            (_, TyKind::Pattern { .. }) => false,
            (TyKind::Pattern { base, .. }, _) => self.casts(base, to),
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

    /// Whether `ty` is an integer type, a parameter that stands for one included.
    fn is_integer(&mut self, ty: TyId) -> bool {
        let int = self.core_trait("Int");
        int.is_ok_and(|int| traits::implements(self.db, self.env, int, ty))
    }

    /// Whether a pointer to a `ty` is an address alone.
    fn is_thin(&self, ty: TyId) -> bool {
        !kinds::is_unsized(self.db, ty) || kinds::is_foreign(self.db, ty)
    }

    /// Every place that is changed or borrowed `&mut` must be writable (spec
    /// 9.2.4).
    fn check_changed(&mut self) {
        for callee in std::mem::take(&mut self.after.closure_calls) {
            if self.closure_kind(callee) == CallKind::CallMut {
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
            Kind::OptValue(base) => self.fixed(self.body.optional_place(base), false),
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
                Kind::OptValue(base) => self.body.optional_place(base),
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
        for (node, in_unsafe) in std::mem::take(&mut self.after.bitcasts) {
            self.check_bitcast(node, in_unsafe);
        }
        for (id, span) in std::mem::take(&mut self.after.fn_values) {
            let captures = self.db.closures[id.0 as usize].captures.as_ref();
            if captures.is_some_and(|captures| !captures.is_empty()) {
                self.error(span, BodyErrorKind::CapturesInFn);
            }
        }
    }

    /// What was written with arguments that were not known then meets what is asked of
    /// them.
    fn check_written(&mut self) {
        let mut notes = Notes::default();
        for (span, written) in std::mem::take(&mut self.after.open_written) {
            let written = written.map(self, &mut |this, arg| this.closed_arg(arg, span));
            notes.written.push((span, written));
        }
        let errors = declarations::written(self.db, self.def, &notes);
        self.body.diagnostics.extend(errors);
        self.body.asked.written.extend(notes.written);
    }

    /// Keeps what was asked of the closures of this body for its instances, each of which
    /// asks for it again: what a branch in a closure does tells what it captures, and
    /// that is known in an instance alone.
    fn keep_asked(&mut self) {
        let mut asked = std::mem::take(&mut self.body.asked);
        if self.body.varying.is_empty() {
            return;
        }
        for AskedTrait { ty, def, args, span } in std::mem::take(&mut self.after.asked) {
            let args = self.db.types.list(args).to_vec();
            let args: Vec<Arg> = args.into_iter().map(|arg| self.closed_arg(arg, span)).collect();
            asked.traits.push(AskedTrait {
                ty: self.closed(ty, span),
                def,
                args: self.db.types.list_of(&args),
                span,
            });
        }
        let types = &self.db.types;
        asked.written.retain(|(_, written)| written.is_open(types));
        self.body.asked = asked;
    }

    /// Each constant that a bound fixes has that value for the type (spec 6.1.6).
    fn check_fixed_values(&mut self) {
        for FixedValue { of, args, item, wanted, span } in std::mem::take(&mut self.after.fixed_values) {
            let (of, args) = (self.resolve(of), self.resolve_args(args));
            let fits = traits::value_fits(self.db, self.env, (of, args), item, wanted);
            let parts = self.db.types.list(args).iter().copied().chain([Arg::Ty(of)]);
            // What cannot be inferred is reported too.
            let is_reported = self.db.types.has_vars(Arg::Value(wanted))
                || parts.into_iter().any(|part| self.db.types.has_error(part));
            if (fits == Fit::Yes) || is_reported {
                continue;
            }
            let (ty, name) = (self.show(of), self.db.name_of(item));
            let wanted = self.db.show_value(wanted);
            self.error(
                span,
                match fits {
                    Fit::No => BodyErrorKind::FixedValue { ty, name, wanted },
                    _ => BodyErrorKind::FixedUnknown { ty, name, wanted },
                },
            );
        }
    }

    /// The two types of a `bitcast` have one size, and without `unsafe` both are `Bits`
    /// (spec 10.17.15).
    fn check_bitcast(&mut self, node: Node, in_unsafe: bool) {
        let span = self.body[node].span;
        let Kind::Call { ref args, .. } = self.body[node].kind else { return };
        let Some(&from) = args.first() else { return };
        let (from, to) = (self.body[from].ty, self.body[node].ty);
        if self.is_error(from) || self.is_error(to) {
            return;
        }
        if !in_unsafe && !(self.is_core(from, "Bits") && self.is_core(to, "Bits")) {
            let what = "`bitcast` between types that are not both `Bits`";
            self.error(span, BodyErrorKind::NeedsUnsafe { what });
        }
        if from == to {
            return;
        }
        let size = layout::size_value(self.db, self.env, from);
        if size.is_some() && (size == layout::size_value(self.db, self.env, to)) {
            return;
        }
        let kind = match (
            layout::extent(self.db, self.env, from),
            layout::extent(self.db, self.env, to),
        ) {
            (Some(Extent::Open(ty)), _) | (_, Some(Extent::Open(ty))) => {
                BodyErrorKind::BitcastOpen { ty: self.show(ty) }
            }
            (Some(a), Some(b)) if a == b => return,
            (Some(Extent::Bytes(a)), Some(Extent::Bytes(b))) => {
                let (from, to) = (self.show(from), self.show(to));
                BodyErrorKind::BitcastSize { from, to, sizes: (a, b) }
            }
            // One is a pointer to what may have no size.
            (Some(_), Some(_)) => BodyErrorKind::BitcastOpen { ty: self.show(from) },
            // A type without a layout is reported where its size is asked for.
            (None, _) | (_, None) => return,
        };
        self.error(span, kind);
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
        for Bound { node, isa, reg } in std::mem::take(&mut self.after.registers) {
            let ty = self.body[node].ty;
            let fits = match self.db.types.kind(ty) {
                TyKind::Float { .. } | TyKind::Error(_) | TyKind::Never => true,
                TyKind::Ref { to, .. } | TyKind::Raw { to, .. } => self.is_thin(to),
                _ => values::kind_of(self.db, ty).is_some(),
            };
            if !fits {
                let ty = self.db.show(ty);
                self.error(self.body[node].span, BodyErrorKind::RegisterValue { ty });
                continue;
            }
            self.check_register_size(node, isa, reg);
        }
        for node in std::mem::take(&mut self.after.immediates) {
            let ty = self.body[node].ty;
            let is_number = matches!(
                self.db.types.kind(ty),
                TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Error(_) | TyKind::Never
            );
            if !is_number {
                let ty = self.db.show(ty);
                self.error(self.body[node].span, BodyErrorKind::Immediate { ty });
            }
        }
    }

    /// A register has a value of its own size, or a smaller one in its low part. The two
    /// sizes of the registers for floats of `arm` are different registers.
    fn check_register_size(&mut self, node: Node, isa: &'static dyn Isa, reg: Option<Reg>) {
        let ty = self.body[node].ty;
        let bytes = match self.db.types.kind(ty) {
            TyKind::Error(_) | TyKind::Never => return,
            TyKind::Ref { .. } | TyKind::Raw { .. } | TyKind::Size { .. } => isa.word(),
            _ => self.db.layout(ty).map_or(0, |layout| layout.size),
        };
        let is_float = matches!(self.db.types.kind(ty), TyKind::Float { .. });
        let fits = |least: u64, most: u64| (bytes >= least) && (bytes <= most);
        let (holds, fits) = match reg {
            Some(reg) if (reg.bank == Bank::Vector) && (isa.arch() == Arch::Arm) => {
                let own = u64::from(reg.count) * 4;
                (own, if own == 8 { fits(8, 8) } else { fits(0, 4) })
            }
            Some(Reg { bank: Bank::Vector, .. }) => (8, fits(0, 8)),
            None if is_float => (8, fits(0, 8)),
            _ => (isa.word(), fits(0, isa.word())),
        };
        if !fits {
            let ty = self.db.show(ty);
            let kind = BodyErrorKind::RegisterSize { isa: isa.name(), holds, ty, bytes };
            self.error(self.body[node].span, kind);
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
                | Kind::Later { args, .. }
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
            if !traits::implements(self.db, self.env, sized, ty) {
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
    /// `around`. Adds each `comptime` expression in `root` to `inside`.
    fn each_name_within(&mut self, root: Node, around: Span, inside: &mut HashSet<Node>) {
        let mut left = vec![root];
        while let Some(node) = left.pop() {
            match self.body[node].kind {
                Kind::Local(local) => {
                    let name = self.body.locals[local.index()].name;
                    if !within(name.span, around) {
                        let kind = self.run_time_name(local, name.name);
                        self.error(self.body[node].span, kind);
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
        match self.types.has_vars(Arg::Value(value)) {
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
