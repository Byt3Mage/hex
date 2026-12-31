//! Patterns (spec 9.12). A pattern is checked against the type of what it
//! matches, going through references where it takes a value apart, and from
//! there on it binds references to the parts.

use hex_syntax::{
    ast::{self, ExprId, FieldPat, Ident, PatId},
    list::List,
    span::Span,
    stack,
};

use super::{
    BodyErrorKind, Checker, Number, Want,
    places::{Part, Parts, Shape},
    tree::{Coercion, FnRef, Kind, Node, Pat, PatKind, PatNode},
};
use crate::{
    eval::Spot,
    resolve::{Builtin, DefKind, LocalId, PatRes, Res},
    types::{
        items::{ConstKind, GenericParam, ParamKind},
        kinds,
        lower::plain,
        sets,
        ty::{Arg, Field, GenericId, TyId, TyKind, ValueId},
        value::{Op, Value},
        values,
    },
};

/// How the parts of a value are bound: `None` by value, and otherwise by
/// reference, `&mut` when true.
pub type Mode = Option<bool>;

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
        self.matched_by(value, |this| this.pattern(pat, ty))
    }

    /// The pattern that `f` gives for `value`.
    pub fn matched_by(&mut self, value: Node, f: impl FnOnce(&mut Self) -> PatNode) -> PatNode {
        let before = self.body.pats.len();
        let pat = f(self);
        let binds_mut = |pat: &Pat| matches!(pat.kind, PatKind::Bind { by_ref: Some(true), .. });
        if self.body.pats[before..].iter().any(binds_mut) && self.body.is_place(value) {
            let span = self.body[value].span;
            self.make_mutable(value, span);
            self.after.taken_apart.push(value);
        }
        pat
    }

    pub fn pat(&mut self, kind: PatKind, ty: TyId, span: Span) -> PatNode {
        self.body.pats.push(Pat { kind, ty, span });
        PatNode(self.body.pats.len() as u32 - 1)
    }

    pub fn pattern_in(&mut self, pat: PatId, ty: TyId, mode: Mode) -> PatNode {
        stack::deep(|| self.pattern_kind(pat, ty, mode))
    }

    fn pattern_kind(&mut self, pat: PatId, ty: TyId, mode: Mode) -> PatNode {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let span = ast[pat].span;
        match ast[pat].kind {
            ast::PatKind::Wild => self.pat(PatKind::Wild, ty, span),
            ast::PatKind::Bind { .. } => match self.res.pats.get(&pat) {
                Some(&PatRes::Binding(local)) => self.bind(self.local(local), ty, mode, span),
                Some(&PatRes::Named(res)) => self.named_pattern(res, ty, span),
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
            ast::PatKind::Path(expr) if self.lower(|lower| lower.is_type_expr(expr)) => {
                let own = self.lower(|lower| lower.ty(expr));
                self.type_pattern(own, ty, span)
            }
            ast::PatKind::Lit(expr) | ast::PatKind::Path(expr) => {
                let node = self.expr(expr, Want::Nothing);
                self.value_pattern(node, ty, span)
            }
            ast::PatKind::Variant(name) => {
                self.behind(ty, mode, span, |this, ty, _| this.variant_pattern(name, ty, span))
            }
            // `match` writes out the arms that have one, and the parser puts it nowhere
            // else.
            ast::PatKind::Comptime(_) => self.pattern_failed(pat, ty),
            ast::PatKind::Range { start, end, inclusive } => {
                let mut bound = |bound: Option<ExprId>| bound.map(|bound| self.expr(bound, Want::Nothing));
                let (low, high) = (bound(start), bound(end));
                self.behind(ty, mode, span, |this, ty, _| {
                    this.range_pattern(low, high, inclusive, ty, span)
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
            ast::PatKind::Rest { .. } | ast::PatKind::Macro(_) | ast::PatKind::Error => self.pattern_failed(pat, ty),
        }
    }

    /// The name of `res`, which is known at compile time.
    fn named_pattern(&mut self, res: Res, ty: TyId, span: Span) -> PatNode {
        let own = match res {
            Res::Def(def) if self.db.def(def).kind == DefKind::Const => match self.db.const_item(def).kind {
                ConstKind::Type { value: Some(own), .. } => Some(own),
                ConstKind::Type { .. } => None,
                _ => {
                    let node = self.constant_use(FnRef { def, args: List::EMPTY }, span);
                    return self.value_pattern(node, ty, span);
                }
            },
            Res::Def(def) => {
                let shapes = self.db.param_shapes(def);
                let has_args = shapes.iter().any(|shape| !matches!(shape, ParamKind::Origin { .. }));
                (!has_args).then(|| {
                    let args = self.db.erased_member_args(def);
                    self.intern(TyKind::Named { def, args })
                })
            }
            Res::Builtin(Builtin::Any) => {
                let kind = TyKind::Any { traits: List::EMPTY, origin: self.db.types.erased };
                Some(self.intern(kind))
            }
            Res::Builtin(builtin) => plain(builtin).map(|kind| self.intern(kind)),
            Res::Generic { owner, index } => {
                let id = GenericId { owner, index };
                let is_type = |param: GenericParam| matches!(param.kind, ParamKind::Type(_));
                if !self.db.generic_param(id).is_some_and(is_type) {
                    let name = self.source(span);
                    return self.pattern_error(span, BodyErrorKind::PatternParam { name });
                }
                Some(self.intern(TyKind::Param(id)))
            }
            Res::Local(_) | Res::SelfType(_) => unreachable!("neither is a name that stands for itself"),
        };
        match own {
            Some(own) => self.type_pattern(own, ty, span),
            None => {
                let name = self.source(span);
                self.pattern_error(span, BodyErrorKind::PatternTypeArgs { name })
            }
        }
    }

    /// The type `own`, which matches a type that is the same.
    fn type_pattern(&mut self, own: TyId, ty: TyId, span: Span) -> PatNode {
        self.behind(ty, None, span, |this, ty, _| {
            let own = this.db.types.erase(own);
            if this.is_error(own) {
                return this.pat(PatKind::Error, own, span);
            }
            if !matches!(this.kind(ty), TyKind::Type(_)) {
                let (name, ty) = (this.source(span), this.show(ty));
                return this.pattern_error(span, BodyErrorKind::PatternIsType { name, ty });
            }
            this.looks_at(own, span);
            this.pat(PatKind::Type(own), ty, span)
        })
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
    pub fn behind(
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
            let is_new = self.unify(own, ty);
            debug_assert!(is_new, "a local has no type before the pattern that binds it");
            self.body.locals[local.index()].closure = self.in_closure;
            if mode.is_some() && self.body.locals[local.index()].mutable {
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
        let own = self.base_of(own);
        // A string is behind a reference itself, so it is compared before
        // going through the last one.
        let mut layers = Vec::new();
        let mut ty = self.known(ty, span);
        loop {
            let base = self.base_of(ty);
            if self.unify(own, base) {
                break;
            }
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
                return self.behind_layers(layers, |this| this.constant_pattern(of, own, span), span);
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
    fn constant_pattern(&mut self, of: FnRef, ty: TyId, span: Span) -> PatNode {
        let args = self.resolve_args(of.args);
        if !self.db.types.are_known(args) {
            let what = self.source(span);
            return self.pattern_error(span, BodyErrorKind::PatternParam { name: what });
        }
        match self.computed(FnRef { args, ..of }) {
            Some(data) => {
                let ty = self.resolve(ty);
                stack::deep(|| self.pattern_of(data.into(), ty, span))
            }
            None => {
                let reported = self.failed_already(span);
                let ty = self.db.types.error(reported);
                self.pat(PatKind::Error, ty, span)
            }
        }
    }

    /// The pattern for what is at `spot`, a value of the type `ty`.
    fn pattern_of(&mut self, spot: Spot, ty: TyId, span: Span) -> PatNode {
        if let Some(value) = self.db.known_at(spot, ty) {
            return self.number_pattern(value, ty, span);
        }
        let kind = match self.db.types.kind(ty) {
            TyKind::Void => PatKind::Wild,
            TyKind::Float { .. } => PatKind::Float(self.db.float_at(spot, ty)),
            TyKind::Type(_) => PatKind::Type(self.db.type_at(spot)),
            TyKind::Ref { to, .. } if self.db.types.kind(to) == TyKind::Str => {
                let text = self.db.text_at(spot);
                PatKind::Str(self.db.interner.intern(&text))
            }
            TyKind::Array(elem, _) => {
                let (len, size) = (
                    self.db.types.array_len(ty),
                    self.db.layout(elem).map(|layout| layout.size),
                );
                let (Some(len), Ok(size)) = (len, size) else { return self.no_pattern(span) };
                let front = (0..u64::from(len)).map(|index| self.pattern_of(spot.plus(index * size), elem, span));
                PatKind::Slice {
                    front: front.collect(),
                    rest: false,
                    middle: None,
                    back: Vec::new(),
                }
            }
            _ => match self.parts(ty) {
                Some(parts) if parts.fields.iter().all(|part| part.visible) => {
                    return self.pattern_of_parts(spot, ty, &parts, span);
                }
                _ => return self.no_pattern(span),
            },
        };
        self.pat(kind, ty, span)
    }

    fn pattern_of_parts(&mut self, spot: Spot, ty: TyId, parts: &Parts, span: Span) -> PatNode {
        let kind = match parts.shape {
            Shape::Raw => return self.no_pattern(span),
            Shape::Union => match self.db.variant_at(spot, ty) {
                Some((variant, at, part)) => {
                    let is_void = self.db.types.kind(part) == TyKind::Void;
                    let payload = (!is_void).then(|| self.pattern_of(at, part, span));
                    PatKind::Union { variant, payload }
                }
                None => return self.no_pattern(span),
            },
            Shape::Struct => {
                let mut fields = Vec::with_capacity(parts.fields.len());
                for (index, part) in parts.fields.iter().enumerate() {
                    let Some((at, own)) = self.db.part_at(spot, ty, part.name) else { return self.no_pattern(span) };
                    fields.push((index as u32, self.pattern_of(at, own, span)));
                }
                PatKind::Struct(fields)
            }
            Shape::Packed => {
                let bits = self.db.bits_at(spot, ty);
                return self.pattern_of_bits(bits, ty, parts, span);
            }
        };
        self.pat(kind, ty, span)
    }

    /// The pattern for the packed struct `ty` whose fields are in `bits`.
    fn pattern_of_bits(&mut self, bits: u64, ty: TyId, parts: &Parts, span: Span) -> PatNode {
        let mut left = bits;
        let mut fields = Vec::with_capacity(parts.fields.len());
        for (index, part) in parts.fields.iter().enumerate() {
            let width = kinds::packed_width(self.db, part.ty).unwrap_or(0);
            let own = if width < 64 { left & ((1 << width) - 1) } else { left };
            left = left.checked_shr(width).unwrap_or(0);
            let pat = match self.parts(part.ty) {
                Some(inner) if inner.shape == Shape::Packed => self.pattern_of_bits(own, part.ty, &inner, span),
                _ => match self.db.known_of_bits(own, width, part.ty) {
                    Some(value) => self.number_pattern(value, part.ty, span),
                    None => return self.no_pattern(span),
                },
            };
            fields.push((index as u32, pat));
        }
        self.pat(PatKind::Struct(fields), ty, span)
    }

    /// The pattern for a value that types can hold. The variant of a union is one.
    fn number_pattern(&mut self, value: i128, ty: TyId, span: Span) -> PatNode {
        let kind = match values::tags(self.db, ty) {
            None => PatKind::Value(value),
            Some(tags) => match tags.iter().position(|tag| tag.value == value) {
                Some(variant) => PatKind::Union { variant: variant as u32, payload: None },
                None => return self.no_pattern(span),
            },
        };
        self.pat(kind, ty, span)
    }

    /// Reports a constant whose value no pattern is written for.
    fn no_pattern(&mut self, span: Span) -> PatNode {
        let name = self.source(span);
        self.pattern_error(span, BodyErrorKind::ConstantPattern { name })
    }

    /// `low..high`, or one with an end left out.
    fn range_pattern(
        &mut self,
        low: Option<Node>,
        high: Option<Node>,
        inclusive: bool,
        ty: TyId,
        span: Span,
    ) -> PatNode {
        let base = self.base_of(ty);
        let mut bounds = [None; 2];
        for (bound, node) in bounds.iter_mut().zip([low, high]) {
            let Some(node) = node else { continue };
            let node = self.plain(node);
            self.same(node, base);
            *bound = Some(match self.bound_of(node, base, span) {
                Ok(value) => value,
                Err(failed) => return failed,
            });
        }
        let is_ordered = matches!(
            self.kind(base),
            TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Char | TyKind::Var { .. } | TyKind::Error(_)
        );
        if !is_ordered {
            return self.wrong_type(ty, span);
        }
        // One that is left out is past every value.
        let low = bounds[0].unwrap_or(i128::MIN);
        let high = bounds[1].map_or(i128::MAX, |high| if inclusive { high } else { high - 1 });
        let least = sets::limits(self.db, base).map_or(low, |(least, _)| least);
        if low.max(least) > high {
            return self.pattern_error(span, BodyErrorKind::EmptyRange);
        }
        self.pat(PatKind::Range(low, high), ty, span)
    }

    /// The value of `node`, the bound of a range of values of the type `ty`.
    fn bound_of(&mut self, node: Node, ty: TyId, span: Span) -> Result<i128, PatNode> {
        let mut inner = node;
        while let Kind::Coerce { how: Coercion::Pattern, value } = self.body[inner].kind {
            inner = value;
        }
        match self.body[inner].kind {
            Kind::Int(value) => Ok(value),
            Kind::Char(value) => Ok(i128::from(value as u32)),
            Kind::Const(of) => {
                let pat = self.constant_pattern(of, ty, self.body[inner].span);
                match self.body[pat].kind {
                    PatKind::Value(value) => Ok(value),
                    PatKind::Error => Err(pat),
                    _ => Err(self.wrong_type(ty, span)),
                }
            }
            Kind::Error => Err(self.pat(PatKind::Error, ty, span)),
            _ => Err(self.wrong_type(ty, span)),
        }
    }

    /// The type that a pattern type is on, and any other type itself.
    fn base_of(&self, ty: TyId) -> TyId {
        self.db.types.base(self.shallow(ty))
    }

    /// Whether `pat` binds the whole of what it matches by reference.
    fn binds_by_ref(&self, pat: PatNode) -> bool {
        match self.body[pat].kind {
            PatKind::Bind { by_ref, .. } => by_ref.is_some(),
            PatKind::Or(ref alternatives) => alternatives.iter().any(|&pat| self.binds_by_ref(pat)),
            _ => false,
        }
    }

    fn struct_pattern(&mut self, fields: &[FieldPat], rest: bool, ty: TyId, mode: Mode, span: Span) -> PatNode {
        let named = fields.iter().find_map(|field| match field {
            FieldPat::Named { name, .. } => Some(name.span),
            _ => None,
        });
        self.see_from(named.unwrap_or(span));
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
                    if let (Some(PatRes::Named(_)), Some(index)) = (self.res.pats.get(&pat), own) {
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
            if (parts.shape == Shape::Packed) && self.binds_by_ref(pat) {
                self.error(at, BodyErrorKind::PackedByRef);
            }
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
        if is_short && let Some(PatRes::Named(_)) = self.res.pats.get(&pat) {
            let text = self.db.show_field(part.name);
            return self.pattern_error(name.span, BodyErrorKind::ShorthandConstant { name: text });
        }
        let payload = Some(self.pattern_in(pat, part.ty, mode));
        self.pat(PatKind::Union { variant, payload }, ty, span)
    }

    /// Whether `Deref` gives a slice for `ty`, as for a list.
    fn is_list(&mut self, ty: TyId) -> bool {
        let Some(deref) = self.db.core_def("Deref") else { return false };
        if !self.may_implement(ty, deref) {
            return false;
        }
        let target = self.assoc(ty, deref, List::EMPTY, "Target");
        self.select();
        matches!(self.kind(target), TyKind::Slice(_))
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
            _ if self.is_list(ty) => {
                let ty = self.show(ty);
                return self.pattern_error(span, BodyErrorKind::PatternNeedsSlice { ty });
            }
            _ => return self.wrong_type(ty, span),
        };
        let (mut front, mut back, mut middle) = (Vec::new(), Vec::new(), None);
        for (index, &pat) in elems.iter().enumerate() {
            if Some(index) == rest {
                if let Some(&PatRes::Binding(local)) = self.res.pats.get(&pat) {
                    let span = ast.ast[pat].span;
                    middle = Some(self.bind(self.local(local), between, mode, span));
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
