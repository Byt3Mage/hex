//! Patterns (spec 9.12). A pattern is checked against the type of what it
//! matches, going through references where it takes a value apart, and from
//! there on it binds references to the parts.

use hex_syntax::{
    ast::{self, FieldPat, Ident, PatId},
    list::List,
    span::Span,
    stack,
};

use super::{
    BodyErrorKind, Checker, Number, Want,
    places::{Part, Shape},
    tree::{Body, Coercion, FnRef, Kind, Node, Pat, PatKind, PatNode},
};
use crate::{
    diagnostics::Reported,
    resolve::{DefId, LocalId, PatRes},
    types::{
        items::ConstKind,
        ty::{Arg, Field, TyId, TyKind, ValueId},
        value::{Op, Value},
        values,
    },
};

/// How the parts of a value are bound: `None` by value, and otherwise by
/// reference, `&mut` when true.
type Mode = Option<bool>;

impl Checker<'_> {
    /// Checks `pat` against a value of the type `ty`.
    pub fn pattern(&mut self, pat: PatId, ty: TyId) -> PatNode {
        self.pattern_in(pat, ty, None)
    }

    /// Checks `pat` against `value`.
    pub fn matched(&mut self, pat: PatId, value: Node) -> PatNode {
        self.matched_as(pat, value, self.body[value].ty)
    }

    /// Checks `pat` against `value` as the type `ty`. When the pattern binds
    /// `&mut`s to parts of a place, the way to the place must allow it.
    pub fn matched_as(&mut self, pat: PatId, value: Node, ty: TyId) -> PatNode {
        let before = self.body.pats.len();
        let pat = self.pattern(pat, ty);
        let binds_mut = |pat: &Pat| matches!(pat.kind, PatKind::Bind { by_ref: Some(true), .. });
        if self.body.pats[before..].iter().any(binds_mut) && self.body.is_place(value) {
            let span = self.body[value].span;
            self.make_mutable(value, span);
            self.after.taken_apart.push(value);
        }
        pat
    }

    fn pat(&mut self, kind: PatKind, ty: TyId, span: Span) -> PatNode {
        self.body.pats.push(Pat { kind, ty, span });
        PatNode(self.body.pats.len() as u32 - 1)
    }

    fn pattern_in(&mut self, pat: PatId, ty: TyId, mode: Mode) -> PatNode {
        stack::deep(|| self.pattern_kind(pat, ty, mode))
    }

    fn pattern_kind(&mut self, pat: PatId, ty: TyId, mode: Mode) -> PatNode {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let span = ast[pat].span;
        match ast[pat].kind {
            ast::PatKind::Wild => self.pat(PatKind::Wild, ty, span),
            ast::PatKind::Bind { .. } => match self.res.pats.get(&pat) {
                Some(&PatRes::Binding(local)) => self.bind(local, ty, mode, span),
                Some(&PatRes::Const(def)) => {
                    let of = FnRef { def, args: List::EMPTY };
                    let node = self.constant_use(of, span);
                    self.value_pattern(node, ty, span)
                }
                None => self.pattern_failed(pat, ty),
            },
            ast::PatKind::Or(alternatives) => {
                let mut nodes = Vec::with_capacity(alternatives.len());
                for &pat in ast.list(alternatives) {
                    nodes.push(self.pattern_in(pat, ty, mode));
                }
                self.pat(PatKind::Or(nodes), ty, span)
            }
            ast::PatKind::Path(expr) if let Some((union, name)) = self.variant_path(expr) => {
                self.behind(ty, mode, span, |this, ty, _| {
                    if !this.unify(union, ty) {
                        let (expected, found) = (this.show(ty), this.show(union));
                        return this.pattern_error(span, BodyErrorKind::Mismatch { expected, found });
                    }
                    this.variant_pattern(name, ty, span)
                })
            }
            ast::PatKind::Lit(expr) | ast::PatKind::Path(expr) => {
                let node = self.expr(expr, Want::Nothing);
                self.value_pattern(node, ty, span)
            }
            ast::PatKind::Variant(name) => {
                self.behind(ty, mode, span, |this, ty, _| this.variant_pattern(name, ty, span))
            }
            ast::PatKind::Comptime(_) => self.behind(ty, mode, span, |this, ty, _| {
                let hint = match this.kind(ty) {
                    TyKind::Bool => "",
                    _ if this.is_tag(ty) => "",
                    TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Char | TyKind::Var { .. } => {
                        "; match the values that are needed"
                    }
                    _ if this.is_union(ty) => " with payloads; write `.{ comptime t: x }`",
                    _ => return this.comptime_pattern(ty, "", false, span),
                };
                this.comptime_pattern(ty, hint, hint.is_empty(), span)
            }),
            ast::PatKind::Range { start, end, inclusive } => {
                let (low, high) = (self.expr(start, Want::Nothing), self.expr(end, Want::Nothing));
                self.behind(ty, mode, span, |this, ty, _| {
                    this.range_pattern(low, high, inclusive, ty, span)
                })
            }
            ast::PatKind::Struct { fields, .. } if let Some(&FieldPat::Comptime { .. }) = ast.list(fields).first() => {
                self.behind(ty, mode, span, |this, ty, _| {
                    let hint = match this.kind(ty) {
                        TyKind::Bool => "; write `comptime t`",
                        _ => "",
                    };
                    let is_union = this.is_union(ty);
                    this.comptime_pattern(ty, hint, is_union, span)
                })
            }
            ast::PatKind::Struct { ty: written, fields, rest } => {
                let written = written.map(|written| self.open_ty(written));
                self.behind(ty, mode, span, |this, ty, mode| {
                    if let Some(written) = written
                        && !this.unify(written, ty)
                    {
                        let (expected, found) = (this.show(ty), this.show(written));
                        return this.pattern_error(span, BodyErrorKind::Mismatch { expected, found });
                    }
                    this.struct_pattern(ast.list(fields), rest, ty, mode, span)
                })
            }
            ast::PatKind::Slice(elems) => self.behind(ty, mode, span, |this, ty, mode| {
                this.slice_pattern(ast.list(elems), ty, mode, span)
            }),
            ast::PatKind::Present(inner) => self.behind(ty, mode, span, |this, ty, mode| match this.outcome(ty) {
                Some(outcome) => {
                    let payload = Some(this.pattern_in(inner, outcome.value, mode));
                    this.pat(PatKind::Union { variant: outcome.success, payload }, ty, span)
                }
                None => this.wrong_type(ty, span),
            }),
            // The parser puts one only among the elements of an array.
            ast::PatKind::Rest { .. } | ast::PatKind::Error => self.pattern_failed(pat, ty),
        }
    }

    /// `.name` or `State::name`, which tests for a variant and nothing else
    /// (spec 9.12.7).
    fn variant_pattern(&mut self, name: Ident, ty: TyId, span: Span) -> PatNode {
        let Some((variant, part)) = self.variant(ty, name.name) else {
            if !self.is_union(ty) {
                return self.wrong_type(ty, span);
            }
            let kind = BodyErrorKind::NoVariant {
                ty: self.show(ty),
                name: self.db.text(name.name).to_string(),
            };
            return self.pattern_error(span, kind);
        };
        match self.see_variant(ty, part, name) {
            Ok(()) => self.pat(PatKind::Union { variant, payload: None }, ty, span),
            Err(reported) => {
                let ty = self.db.types.error(reported);
                self.pat(PatKind::Error, ty, span)
            }
        }
    }

    /// A `comptime` pattern (spec 9.12.16), whose arm is written out for each
    /// value that `ty` has, when it is one that `fits`.
    fn comptime_pattern(&mut self, ty: TyId, hint: &'static str, fits: bool, span: Span) -> PatNode {
        let kind = match fits {
            true => BodyErrorKind::NotYet { what: self.source(span) },
            false => BodyErrorKind::ComptimePatternType { ty: self.show(ty), hint },
        };
        self.pattern_error(span, kind)
    }

    /// A pattern that an earlier stage reported. What it binds has the error
    /// type.
    fn pattern_failed(&mut self, pat: PatId, ty: TyId) -> PatNode {
        let span = self.parsed.ast[pat].span;
        self.pat(PatKind::Error, ty, span)
    }

    /// Reports `kind`, and gives a pattern that stands in.
    fn pattern_error(&mut self, span: Span, kind: BodyErrorKind) -> PatNode {
        let ty = self.error_ty(span, kind);
        self.pat(PatKind::Error, ty, span)
    }

    fn wrong_type(&mut self, ty: TyId, span: Span) -> PatNode {
        let ty = self.show(ty);
        self.pattern_error(span, BodyErrorKind::PatternType { ty })
    }

    /// Checks a pattern that takes a value apart against what `ty` is behind
    /// its references, whose parts are then bound by reference.
    fn behind(
        &mut self,
        ty: TyId,
        mode: Mode,
        span: Span,
        inside: impl FnOnce(&mut Self, TyId, Mode) -> PatNode,
    ) -> PatNode {
        let mut layers = Vec::new();
        let mut mode = mode;
        let mut ty = self.known(ty, span);
        while let TyKind::Ref { mutable, to, .. } = self.kind(ty) {
            layers.push(ty);
            mode = Some(mutable && mode.unwrap_or(true));
            ty = self.known(to, span);
        }
        let inside = |this: &mut Self| match this.is_error(ty) {
            true => this.pat(PatKind::Error, ty, span),
            false => inside(this, ty, mode),
        };
        self.behind_layers(layers, inside, span)
    }

    fn bind(&mut self, local: LocalId, ty: TyId, mode: Mode, span: Span) -> PatNode {
        let ty = match mode {
            Some(mutable) => self.reference(mutable, ty),
            None => ty,
        };
        let own = self.body.locals[local.index()].ty;
        if self.bound.contains(&local) {
            // Another alternative of an or-pattern binds it too.
            if !self.unify(own, ty) {
                let (expected, found) = (self.show(own), self.show(ty));
                self.error(span, BodyErrorKind::Mismatch { expected, found });
            }
        } else {
            self.bound.push(local);
            self.unify(own, ty);
            if mode.is_some() && self.res.locals[local.index()].mutable {
                self.error(span, BodyErrorKind::MutBehindRef);
            }
        }
        self.pat(PatKind::Bind { local, by_ref: mode }, ty, span)
    }

    /// A literal, a variant, or a constant, which `node` holds.
    fn value_pattern(&mut self, node: Node, ty: TyId, span: Span) -> PatNode {
        let own = self.body[node].ty;
        if self.is_error(own) {
            return self.pat(PatKind::Error, own, span);
        }
        // A string is behind a reference itself, so it is compared before
        // going through the last one.
        let mut layers = Vec::new();
        let mut ty = self.known(ty, span);
        while !self.unify(own, ty) {
            match self.kind(ty) {
                TyKind::Ref { to, .. } => {
                    layers.push(ty);
                    ty = self.known(to, span);
                }
                TyKind::Error(_) => break,
                _ => return self.wrong_type(ty, span),
            }
        }
        let kind = match self.body[node].kind {
            Kind::Const(of) => {
                return self.behind_layers(
                    layers,
                    |this| this.constant_pattern(of, own, span, &mut Vec::new()),
                    span,
                );
            }
            Kind::Int(value) => PatKind::Value(value),
            Kind::Float(bits) => PatKind::Float(bits),
            Kind::Str(text) => PatKind::Str(text),
            Kind::Char(value) => PatKind::Value(i128::from(value as u32)),
            Kind::Bool(value) => PatKind::Value(value.into()),
            Kind::Union { variant, payload: None } => PatKind::Union { variant, payload: None },
            _ => return self.wrong_type(ty, span),
        };
        self.behind_layers(layers, |this| this.pat(kind, ty, span), span)
    }

    /// The pattern `inside`, for what is behind the references `layers`, the
    /// outermost first.
    fn behind_layers(&mut self, layers: Vec<TyId>, inside: impl FnOnce(&mut Self) -> PatNode, span: Span) -> PatNode {
        let mut node = inside(self);
        for ty in layers.into_iter().rev() {
            node = self.pat(PatKind::Deref(node), ty, span);
        }
        node
    }

    /// The pattern that would be written for the value of the constant `of`,
    /// whose type is `ty` (spec 9.12.19).
    /// `around` has the constants whose values it is in.
    fn constant_pattern(&mut self, of: FnRef, ty: TyId, span: Span, around: &mut Vec<DefId>) -> PatNode {
        if around.contains(&of.def) {
            return self.no_pattern(span);
        }
        if let Some(value) = self.constant_value(of.def) {
            let ty = self.resolve(ty);
            let tags = values::tags(self.db, ty);
            let kind = match tags {
                None => Some(PatKind::Value(value)),
                Some(tags) => {
                    let variant = tags.iter().position(|tag| tag.value == value);
                    variant.map(|variant| PatKind::Union { variant: variant as u32, payload: None })
                }
            };
            return match kind {
                Some(kind) => self.pat(kind, ty, span),
                None => self.no_pattern(span),
            };
        }
        let body = self.db.body(of.def);
        if let Some(reported) = Reported::earlier(&body.diagnostics).or_else(|| self.db.types.error_in(body.ret)) {
            let ty = self.db.types.error(reported);
            return self.pat(PatKind::Error, ty, span);
        }
        match body.root {
            Some(root) => {
                around.push(of.def);
                let pat = stack::deep(|| self.written_value(&body, root, span, around));
                around.pop();
                pat
            }
            None => self.no_pattern(span),
        }
    }

    /// The pattern for `node` of `body`, which is in the value of a constant.
    fn written_value(&mut self, body: &Body, node: Node, span: Span, around: &mut Vec<DefId>) -> PatNode {
        let ty = body[node].ty;
        let kind = match body[node].kind {
            Kind::Error => PatKind::Error,
            Kind::Int(value) => PatKind::Value(value),
            Kind::Float(bits) => PatKind::Float(bits),
            Kind::Str(text) => PatKind::Str(text),
            Kind::Char(value) => PatKind::Value(i128::from(value as u32)),
            Kind::Bool(value) => PatKind::Value(value.into()),
            Kind::Void => PatKind::Wild,
            Kind::Const(of) => return self.constant_pattern(of, ty, span, around),
            Kind::Comptime(value) => return self.written_value(body, value, span, around),
            Kind::Coerce { how: Coercion::Success, value } if let Some(outcome) = self.outcome(ty) => {
                let payload = Some(self.written_value(body, value, span, around));
                PatKind::Union { variant: outcome.success, payload }
            }
            Kind::Union { variant, payload } => {
                let payload = payload.map(|value| self.written_value(body, value, span, around));
                PatKind::Union { variant, payload }
            }
            Kind::Struct(ref fields) => {
                let hidden = self
                    .parts(ty)
                    .is_some_and(|parts| parts.fields.iter().any(|part| !part.visible));
                if hidden {
                    return self.no_pattern(span);
                }
                let fields = fields.iter();
                PatKind::Struct(
                    fields
                        .map(|&(index, value)| (index, self.written_value(body, value, span, around)))
                        .collect(),
                )
            }
            Kind::Array(ref elems) => PatKind::Slice {
                front: elems
                    .iter()
                    .map(|&elem| self.written_value(body, elem, span, around))
                    .collect(),
                rest: false,
                middle: None,
                back: Vec::new(),
            },
            Kind::Borrow { .. } | Kind::Coerce { .. } | Kind::Fn(_) | Kind::Closure(_) => return self.no_pattern(span),
            // Its value takes code to know.
            _ => {
                let what = self.source(span);
                return self.pattern_error(span, BodyErrorKind::NotYet { what });
            }
        };
        self.pat(kind, ty, span)
    }

    /// Reports a constant whose value no pattern is written for.
    fn no_pattern(&mut self, span: Span) -> PatNode {
        let name = self.source(span);
        self.pattern_error(span, BodyErrorKind::ConstantPattern { name })
    }

    /// The value of a constant, when it is one that types can hold and takes no
    /// code to know.
    fn constant_value(&mut self, def: DefId) -> Option<i128> {
        match self.db.const_item(def).kind {
            ConstKind::Value { value: Some(value), .. } => self.db.types.value(value).as_constant(),
            _ => None,
        }
    }

    fn range_pattern(&mut self, low: Node, high: Node, inclusive: bool, ty: TyId, span: Span) -> PatNode {
        let mut bounds = [0i128; 2];
        for (bound, node) in bounds.iter_mut().zip([low, high]) {
            self.same(node, ty);
            *bound = match self.body[node].kind {
                Kind::Int(value) => value,
                Kind::Char(value) => i128::from(value as u32),
                Kind::Const(of) => match self.constant_value(of.def) {
                    Some(value) => value,
                    None => {
                        let what = self.source(self.body[node].span);
                        return self.pattern_error(span, BodyErrorKind::NotYet { what });
                    }
                },
                Kind::Error => return self.pat(PatKind::Error, ty, span),
                _ => return self.wrong_type(ty, span),
            };
        }
        let is_ordered = matches!(
            self.kind(ty),
            TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Char | TyKind::Var { .. } | TyKind::Error(_)
        );
        if !is_ordered {
            return self.wrong_type(ty, span);
        }
        let [low, high] = bounds;
        let high = if inclusive { high } else { high - 1 };
        if low > high {
            return self.pattern_error(span, BodyErrorKind::EmptyRange);
        }
        self.pat(PatKind::Range(low, high), ty, span)
    }

    fn struct_pattern(&mut self, fields: &[FieldPat], rest: bool, ty: TyId, mode: Mode, span: Span) -> PatNode {
        let Some(parts) = self.parts(ty) else { return self.wrong_type(ty, span) };
        match parts.shape {
            Shape::Raw => return self.wrong_type(ty, span),
            Shape::Union => return self.union_pattern(fields, rest, &parts.fields, ty, mode, span),
            Shape::Struct | Shape::Packed => {}
        }
        let is_tuple = !parts.fields.is_empty() && parts.fields.iter().all(|part| matches!(part.name, Field::Index(_)));
        let mut out: Vec<(u32, PatNode)> = Vec::with_capacity(fields.len());
        for (position, field) in fields.iter().enumerate() {
            let (name, at, pat) = match *field {
                FieldPat::Named { name, pat } => (Field::Named(name.name), name.span, pat),
                FieldPat::Positional(pat) if is_tuple => {
                    (Field::Index(position as u32), self.parsed.ast[pat].span, pat)
                }
                FieldPat::Positional(pat) => {
                    let at = self.parsed.ast[pat].span;
                    let ast::PatKind::Bind { name, .. } = self.parsed.ast[pat].kind else {
                        return self.wrong_type(ty, span);
                    };
                    let own = parts
                        .fields
                        .iter()
                        .position(|part| part.name == Field::Named(name.name));
                    if let (Some(PatRes::Const(_)), Some(index)) = (self.res.pats.get(&pat), own) {
                        let name = self.db.text(name.name).to_string();
                        let error = self.pattern_error(at, BodyErrorKind::ShorthandConstant { name });
                        out.push((index as u32, error));
                        continue;
                    }
                    (Field::Named(name.name), at, pat)
                }
                // The parser puts one only alone.
                FieldPat::Comptime { .. } => return self.wrong_type(ty, span),
            };
            let found = parts.fields.iter().position(|part| part.name == name);
            let Some(index) = found else {
                let kind = BodyErrorKind::NoField { ty: self.show(ty), name: self.db.show_field(name) };
                let error = self.error_ty(at, kind);
                self.pattern_in(pat, error, None);
                continue;
            };
            let part = parts.fields[index];
            let index = index as u32;
            if out.iter().any(|&(other, _)| other == index) {
                self.error(at, BodyErrorKind::FieldTwice { name: self.db.show_field(name) });
            } else if !part.visible {
                let kind = BodyErrorKind::PrivateField { ty: self.show(ty), name: self.db.show_field(name) };
                self.error(at, kind);
            }
            let pat = self.pattern_in(pat, part.ty, mode);
            out.push((index, pat));
        }
        if !rest {
            let missing: Vec<String> = parts
                .fields
                .iter()
                .enumerate()
                .filter(|&(index, _)| !out.iter().any(|&(other, _)| other as usize == index))
                .map(|(_, part)| self.db.show_field(part.name))
                .collect();
            if !missing.is_empty() && (out.len() == fields.len()) {
                self.error(span, BodyErrorKind::PatternFields { names: missing.join("`, `") });
            }
        }
        self.pat(PatKind::Struct(out), ty, span)
    }

    fn union_pattern(
        &mut self,
        fields: &[FieldPat],
        rest: bool,
        parts: &[Part],
        ty: TyId,
        mode: Mode,
        span: Span,
    ) -> PatNode {
        let (&[field], false) = (fields, rest) else {
            return self.pattern_error(span, BodyErrorKind::PatternVariant);
        };
        let (name, pat, is_short) = match field {
            FieldPat::Named { name, pat } => (name, pat, false),
            FieldPat::Positional(pat) => match self.parsed.ast[pat].kind {
                ast::PatKind::Bind { name, .. } => (name, pat, true),
                _ => return self.pattern_error(span, BodyErrorKind::PatternVariant),
            },
            FieldPat::Comptime { .. } => return self.wrong_type(ty, span),
        };
        let Some(index) = parts.iter().position(|part| part.name == Field::Named(name.name)) else {
            let kind = BodyErrorKind::NoVariant {
                ty: self.show(ty),
                name: self.db.text(name.name).to_string(),
            };
            return self.pattern_error(name.span, kind);
        };
        let part = parts[index];
        // The mistake is reported, and the payload is checked all the same.
        let _ = self.see_variant(ty, part, name);
        let variant = index as u32;
        if is_short && let Some(PatRes::Const(_)) = self.res.pats.get(&pat) {
            let text = self.db.show_field(part.name);
            return self.pattern_error(name.span, BodyErrorKind::ShorthandConstant { name: text });
        }
        let payload = Some(self.pattern_in(pat, part.ty, mode));
        self.pat(PatKind::Union { variant, payload }, ty, span)
    }

    fn slice_pattern(&mut self, elems: &[PatId], ty: TyId, mode: Mode, span: Span) -> PatNode {
        let ast = self.parsed.clone();
        let is_rest = |pat: &PatId| matches!(ast.ast[*pat].kind, ast::PatKind::Rest { .. });
        let rest = elems.iter().position(is_rest);
        let listed = elems.len() - usize::from(rest.is_some());
        let (elem, between) = match self.kind(ty) {
            TyKind::Slice(elem) => (elem, ty),
            TyKind::Array(elem, len) => {
                let count = self.db.types.intern_value(Value::constant(listed as i128));
                let known = {
                    let len = self.resolve_len(len);
                    self.db.types.value(len).as_constant()
                };
                let fits = match (rest, known) {
                    (None, _) => self.equate_values(len, count),
                    (Some(_), Some(len)) => listed as i128 <= len,
                    // Whether it has as many is not known.
                    (Some(_), None) => listed == 0,
                };
                if !fits {
                    let expected = self.db.show_value(len);
                    return self.pattern_error(span, BodyErrorKind::PatternLength { expected, found: listed });
                }
                let between = match self.length(Op::Sub, len, count) {
                    Some(len) => self.intern(TyKind::Array(elem, len)),
                    None => ty,
                };
                (elem, between)
            }
            _ => return self.wrong_type(ty, span),
        };
        let (mut front, mut back, mut middle) = (Vec::new(), Vec::new(), None);
        for (index, &pat) in elems.iter().enumerate() {
            if Some(index) == rest {
                if let Some(&PatRes::Binding(local)) = self.res.pats.get(&pat) {
                    let span = ast.ast[pat].span;
                    middle = Some(self.bind(local, between, mode, span));
                }
                continue;
            }
            let node = self.pattern_in(pat, elem, mode);
            match rest {
                Some(rest) if index > rest => back.push(node),
                _ => front.push(node),
            }
        }
        self.pat(PatKind::Slice { front, rest: rest.is_some(), middle, back }, ty, span)
    }

    fn resolve_len(&mut self, len: ValueId) -> ValueId {
        match self.resolve_arg(Arg::Value(len)) {
            Arg::Value(len) => len,
            _ => len,
        }
    }
}

/// The value of a number, for a message.
pub fn show_number(number: Number) -> String {
    match number {
        Number::Int(value) => value.to_string(),
        Number::Float(value) => value.to_string(),
    }
}
