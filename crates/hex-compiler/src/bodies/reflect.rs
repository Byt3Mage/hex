//! What a body does with types, descriptions, and `Field`s that are computed at
//! compile time (spec 7.5.7, 7.7, and 7.8), and the check that no value which exists
//! only then is left for run time (5.6.4).

use hex_syntax::{
    ast::{ExprId, ExprKind, FieldInit},
    list::List,
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Want,
    calls::Args,
    comptime::within,
    lookup::Callee,
    places::{Part, Shape},
    runs_at_comptime,
    tree::{Deciding, FnRef, Kind, Later, Node, Stands, Stmt},
};
use crate::{
    diagnostics::{Diagnostic, Reported},
    eval::Spot,
    resolve::{DefId, Res},
    types::{
        TypeErrorKind,
        ty::{Arg, Field, TyId, TyKind},
        value::Value,
        values,
    },
};

/// What says which field or variant is meant.
pub enum By {
    /// Its name, as it would be written after a `.`.
    Name(Field),
    /// A `Field` that `Field::def` made, which also gives the type.
    Typed(Field, TyId),
    /// A `Field` of a description, which gives access to the field.
    Of(FieldValue),
}

/// What a `Field` of a description holds.
pub struct FieldValue {
    pub name: String,
    pub ty: TyId,
    pub owner: TyId,
    pub index: u32,
}

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Computed types and numbers

    /// What `expr` gives where a type is written: a value of the type `ty` that types
    /// can hold, or for `None`, a type.
    pub fn computed_arg(&mut self, expr: ExprId, ty: Option<TyId>) -> Result<Arg, Reported> {
        let parsed = self.parsed.clone();
        let span = self.span(expr);
        if let (ExprKind::Builtin { args, .. }, Some(&Res::Def(def))) =
            (parsed.ast[expr].kind, self.res.names.get(&expr))
            && let &[operand] = parsed.ast.list(args)
            && (self.db.name_of(def) == "typeof")
        {
            let in_typeof = std::mem::replace(&mut self.in_typeof, true);
            let operand = self.expr(operand, Want::Nothing);
            self.in_typeof = in_typeof;
            if let Kind::Varying(_) = self.body[operand].kind {
                return Err(self.error(span, BodyErrorKind::TypeDepends));
            }
            return Ok(Arg::Ty(self.body[operand].ty));
        }
        let named = match self.res.names.get(&expr) {
            Some(&Res::Local(name)) if ty.is_none() && matches!(self.stands_for(name), Stands::Local(_)) => {
                let local = self.local(name);
                let is_type =
                    !self.is_outside(name) && matches!(self.kind(self.body.locals[local.index()].ty), TyKind::Type(_));
                if is_type {
                    let text = self.res.locals[name.index()].name.name;
                    let kind = self.run_time_name(name, text);
                    return Err(self.error(span, kind));
                }
                let kind = TypeErrorKind::NotAType { what: self.source(span) };
                return Err(self.type_error(span, kind));
            }
            Some(&Res::Local(name)) => match self.stands_for(name) {
                Stands::Value(of) => Some(of),
                Stands::Failed(reported) => return Err(reported),
                Stands::Local(_) => None,
            },
            _ => None,
        };
        let want = ty.unwrap_or_else(|| self.type_ty());
        let of = match named {
            Some(of) => Some(of),
            None => self.value(span, |inner| inner.expr(expr, Want::To(want))),
        };
        let Some(of) = of else { return Err(self.failed_already(span)) };
        // A name has a type of its own, and an integer of any stands for one of another.
        let mut own_ty = want;
        if named.is_some() && ty.is_some() {
            own_ty = self.value_ty(of);
            let kinds = [own_ty, want].map(|ty| values::kind_of(self.db, ty));
            let are_ints = matches!(kinds, [Some(values::Kind::Int { .. }), Some(values::Kind::Int { .. })]);
            if !are_ints && (self.db.types.erase(own_ty) != self.db.types.erase(want)) {
                return Err(self.no_value_of(expr, want));
            }
        }
        if named.is_some() && self.is_open(of) {
            return Ok(self.db.open_arg(of));
        }
        if self.is_open(of) {
            let what = self.source(span);
            let kind = match ty {
                None => BodyErrorKind::TypeDepends,
                Some(_) => {
                    let on = self.db.settled(of).1;
                    if let Some(asked) = &mut self.asked_on {
                        asked.extend(on);
                    }
                    BodyErrorKind::ValueDepends { what }
                }
            };
            return Err(self.error(span, kind));
        }
        let Some(ty) = ty else {
            let ty = self.db.computed_ty(of, self.def);
            return ty.map(Arg::Ty).ok_or_else(|| self.failed_already(span));
        };
        let Some(data) = self.computed(of) else { return Err(self.failed_already(span)) };
        let value = match values::kind_of(self.db, ty) {
            Some(_) => self.db.known_at(data.into(), own_ty).map(Value::constant),
            None => self.db.same_data(data, ty).map(Value::data),
        };
        match value {
            Some(value) => Ok(Arg::Value(self.db.types.intern_value(value))),
            None => Err(self.failed_already(span)),
        }
    }

    /// Reports that `expr` is not a value of the type `ty`.
    fn no_value_of(&mut self, expr: ExprId, ty: TyId) -> Reported {
        let span = self.span(expr);
        let kind = TypeErrorKind::NotAValueOf { value: self.source(span), ty: self.show(ty) };
        self.type_error(span, kind)
    }

    fn type_error(&mut self, span: Span, kind: TypeErrorKind) -> Reported {
        Reported::report(&mut self.body.diagnostics, Diagnostic::ty(self.file, span, kind))
    }

    /// The proof that something at `span` has an error, which may be in another body.
    pub fn failed_already(&mut self, span: Span) -> Reported {
        self.failed = self.failed.or_else(|| self.db.late_reported());
        match self.reported() {
            Some(reported) => reported,
            None => {
                let what = self.source(span);
                self.error(span, BodyErrorKind::NeedsFailed { what })
            }
        }
    }

    // ---------------------------------------------------------------------
    // Descriptions and fields

    /// `@typeinfo(T)`, a call of the builtin `def`.
    pub fn type_info(&mut self, def: DefId, args: &[ExprId], want: Want, span: Span) -> Node {
        let callee = Callee {
            def,
            outer: List::EMPTY,
            self_ty: None,
            written: None,
        };
        let node = self.call_fn(callee, Args::of(args), want, span);
        if let Kind::Call { callee, .. } = self.body[node].kind
            && let Some(&Arg::Ty(ty)) = self.db.types.list(callee.args).first()
        {
            self.body[node].kind = Kind::TypeInfo { ty, from: self.module };
        }
        let from = self.module;
        if let Kind::Later { what, .. } = &mut self.body[node].kind {
            *what = Later::TypeInfo { from };
        }
        node
    }

    /// What the value `of` names in a type at `span`: it is a `Field`, a `&str`, or a
    /// variant of an all-void union, such as a tag.
    fn named_by(&mut self, of: FnRef, span: Span) -> Option<By> {
        let ty = self.value_ty(of);
        let spot = match self.computed(of) {
            Some(data) => Spot::from(data),
            None => {
                self.failed_already(span);
                return None;
            }
        };
        let is_text = matches!(self.kind(ty), TyKind::Ref { to, .. } if self.kind(to) == TyKind::Str);
        if is_text {
            let text = self.db.text_at(spot);
            return Some(By::Name(self.field_name(&text)));
        }
        if let Some(tags) = crate::types::values::tags(self.db, ty) {
            let number = self.db.known_at(spot, ty)?;
            let tag = tags.iter().find(|tag| tag.value == number)?;
            return Some(By::Name(Field::Named(tag.name)));
        }
        if !matches!(self.kind(ty), TyKind::Named { def, .. } if self.db.core_name(def) == Some("Field")) {
            let ty = self.show(ty);
            self.error(span, BodyErrorKind::NoFieldName { ty });
            return None;
        }
        let part = |this: &mut Self, name: &str| {
            let name = Field::Named(this.db.interner.intern(name));
            this.db.part_at(spot, ty, name)
        };
        let ((name, _), (own, _)) = (part(self, "name")?, part(self, "ty")?);
        let ((owner, _), (index, index_ty)) = (part(self, "owner")?, part(self, "index")?);
        let name = self.db.text_at(name);
        let (own, owner) = (self.db.type_at(own), self.db.type_at(owner));
        // One that `Field::def` made belongs to `void`, which has no fields.
        if self.db.types.kind(owner) == TyKind::Void {
            return Some(By::Typed(self.field_name(&name), own));
        }
        let index = self.db.known_at(index, index_ty)? as u32;
        Some(By::Of(FieldValue { name, ty: own, owner, index }))
    }

    fn field_name(&mut self, text: &str) -> Field {
        match text.parse() {
            Ok(index) => Field::Index(index),
            Err(_) => Field::Named(self.db.interner.intern(text)),
        }
    }

    /// The part of `ty` that `by`, written at `at`, names, with its index.
    pub fn part_by(&mut self, ty: TyId, by: &By, at: Span) -> Option<(Shape, u32, Part)> {
        match by {
            &By::Name(name) => self.part(ty, name),
            &By::Typed(name, given) => {
                let (shape, index, part) = self.part(ty, name)?;
                let own = self.resolve(part.ty);
                if part.visible && (self.db.types.erase(own) != given) {
                    let (given, ty) = (self.show(given), self.show(own));
                    let name = self.db.show_field(name);
                    self.error(at, BodyErrorKind::FieldType { name, given, ty });
                }
                Some((shape, index, part))
            }
            By::Of(field) => {
                let own = self.resolve(ty);
                if self.db.types.erase(own) != self.db.types.erase(field.owner) {
                    return None;
                }
                let parts = self.parts(ty)?;
                let part = parts.fields.get(field.index as usize).copied();
                let same = part.filter(|part| {
                    (self.db.show_field(part.name) == field.name)
                        && (self.db.types.erase(part.ty) == self.db.types.erase(field.ty))
                });
                if same.is_none() {
                    let owner = self.show(field.owner);
                    self.error(at, BodyErrorKind::FieldChanged { owner });
                }
                Some((parts.shape, field.index, Part { visible: true, ..part? }))
            }
        }
    }

    /// Whether what a type has is not known before its parameters are.
    pub fn is_opaque(&self, ty: TyId) -> bool {
        matches!(
            self.kind(ty),
            TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. }
        )
    }

    /// The parameters that the value `of` depends on, and those that it depends on what
    /// a value of the type `ty` has.
    pub fn asked_of(&mut self, of: Option<FnRef>, ty: TyId) -> Vec<u32> {
        let mut on = of.map_or(Vec::new(), |of| self.db.settled(of).1);
        let ty = self.resolve(ty);
        if self.is_opaque(ty) {
            let mut found = Vec::new();
            self.db.params_in(Arg::Ty(ty), self.def, &mut found);
            on.extend(
                found
                    .into_iter()
                    .filter_map(|param| self.db.member_index(self.def, param)),
            );
            on.sort_unstable();
            on.dedup();
        }
        on
    }

    /// `@field(base, by)` (spec 7.7.11)
    pub fn field_by(&mut self, expr: ExprId, base: ExprId, by: ExprId, want: Want, span: Span) -> Node {
        let at = self.span(by);
        let base_at = self.span(base);
        let base = self.expr(base, Want::Nothing);
        let ty = self.known(self.body[base].ty, base_at);
        let ty = self.behind_refs(ty);
        let Some(of) = self.value(at, |inner| inner.expr(by, Want::Nothing)) else {
            return self.failed_here(span);
        };
        let on = self.asked_of(Some(of), ty);
        if !on.is_empty() {
            return self.vary(expr, Deciding::Again, on, want.ty(), span);
        }
        match self.named_by(of, at) {
            Some(by) => self.field_named(base, &by, at, span),
            None => self.failed_here(span),
        }
    }

    /// `@offsetof(ty, by)`, or `@tagoffset(ty)` (spec 7.7.20, 7.7.32).
    pub fn offset(&mut self, expr: ExprId, ty: ExprId, by: Option<ExprId>, span: Span) -> Node {
        let ty_at = self.span(ty);
        let (ty, _) = self.written_ty(ty);
        let usize_ty = self.usize();
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        let mut named = None;
        if let Some(by) = by {
            let at = self.span(by);
            let Some(of) = self.value(at, |inner| inner.expr(by, Want::Nothing)) else {
                return self.failed_here(span);
            };
            let on = self.asked_of(Some(of), ty);
            if !on.is_empty() {
                return self.vary(expr, Deciding::Again, on, Some(usize_ty), span);
            }
            let Some(by) = self.named_by(of, at) else { return self.failed_here(span) };
            named = Some((by, at));
        } else if self.is_opaque(ty) {
            let on = self.asked_of(None, ty);
            return self.vary(expr, Deciding::Again, on, Some(usize_ty), span);
        }
        let part = match named {
            Some((by, at)) => match self.part_by(ty, &by, at) {
                Some((Shape::Packed, ..)) => return self.fail(at, BodyErrorKind::PackedOffset),
                Some((_, index, part)) if part.visible => Some(index),
                found => {
                    let hidden = found.map(|(shape, ..)| (shape, ty));
                    let kind = self.no_part(ty, &by, hidden);
                    return self.fail(at, kind);
                }
            },
            None if self.is_union(ty) => None,
            None => {
                let kind = BodyErrorKind::NoTag {
                    name: "tagoffset".to_string(),
                    ty: self.show(ty),
                    hint: "",
                };
                return self.fail(ty_at, kind);
            }
        };
        self.node(Kind::Offset { ty, part }, usize_ty, span)
    }

    /// `@construct(ty, fields, values)` (spec 7.8.18)
    pub fn construct(&mut self, expr: ExprId, ty: ExprId, fields: ExprId, values: ExprId, span: Span) -> Node {
        let ty_at = self.span(ty);
        let (ty, _) = self.written_ty(ty);
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        let at = self.span(fields);
        let Some(of) = self.value(at, |inner| inner.expr(fields, Want::Nothing)) else {
            return self.failed_here(span);
        };
        let on = self.asked_of(Some(of), ty);
        if !on.is_empty() {
            return self.vary(expr, Deciding::Again, on, Some(ty), span);
        }
        let Some(names) = self.elements_of(of, at) else {
            let ty = self.value_ty(of);
            let ty = self.show(ty);
            return self.fail(at, BodyErrorKind::NoFieldName { ty });
        };
        let Some(parts) = self.parts(ty) else {
            let ty = self.show(ty);
            return self.fail(ty_at, BodyErrorKind::NotAStruct { ty });
        };
        let mut taken: Vec<(u32, Part)> = Vec::with_capacity(names.len());
        for of in names {
            let Some(by) = self.named_by(of, at) else { return self.failed_here(span) };
            match self.part_by(ty, &by, at) {
                Some((_, index, part)) if part.visible => taken.push((index, part)),
                found => {
                    let hidden = found.map(|(shape, ..)| (shape, ty));
                    let kind = self.no_part(ty, &by, hidden);
                    return self.fail(at, kind);
                }
            }
        }
        let Some(values) = self.construct_values(values, &taken) else { return self.failed_here(span) };
        let is_union = matches!(parts.shape, Shape::Union | Shape::Raw);
        if is_union {
            let (&[(variant, _)], &[payload]) = (&taken[..], &values[..]) else {
                return self.fail(at, BodyErrorKind::OneVariant);
            };
            return self.node(Kind::Union { variant, payload: Some(payload) }, ty, span);
        }
        let mut given = vec![false; parts.fields.len()];
        for &(index, part) in &taken {
            if std::mem::replace(&mut given[index as usize], true) {
                let name = self.db.show_field(part.name);
                return self.fail(at, BodyErrorKind::FieldTwice { name });
            }
        }
        let missing = parts.fields.iter().zip(&given).filter(|&(_, &given)| !given);
        let missing: Vec<String> = missing.map(|(part, _)| self.db.show_field(part.name)).collect();
        if !missing.is_empty() {
            let kind = BodyErrorKind::MissingFields { ty: self.show(ty), names: missing.join("`, `") };
            return self.fail(at, kind);
        }
        let fields = taken
            .iter()
            .zip(values)
            .map(|(&(index, _), value)| (index, value))
            .collect();
        self.node(Kind::Struct(fields), ty, span)
    }

    /// The elements of the tuple `values`, each as a value for the part of `taken` at
    /// its position.
    fn construct_values(&mut self, values: ExprId, taken: &[(u32, Part)]) -> Option<Vec<Node>> {
        let parsed = self.parsed.clone();
        let at = self.span(values);
        let mut written = Some(Vec::new());
        if let ExprKind::StructLit { ty: None, fields } = parsed.ast[values].kind {
            for &field in parsed.ast.list(fields) {
                match field {
                    FieldInit::Positional(value) if !matches!(parsed.ast[value].kind, ExprKind::Spread(_)) => {
                        written.iter_mut().for_each(|written| written.push(value));
                    }
                    _ => written = None,
                }
            }
        } else {
            written = None;
        }
        let has_all = |this: &mut Self, count: usize| {
            if count != taken.len() {
                let kind = BodyErrorKind::ConstructCount { fields: taken.len(), values: count };
                this.error(at, kind);
            }
            count == taken.len()
        };
        if let Some(written) = written {
            if !has_all(self, written.len()) {
                return None;
            }
            let values = written.into_iter().zip(taken);
            return Some(
                values
                    .map(|(value, (_, part))| self.expr(value, Want::To(part.ty)))
                    .collect(),
            );
        }
        let node = self.expr(values, Want::Nothing);
        let ty = self.known(self.body[node].ty, at);
        if self.is_error(ty) {
            return None;
        }
        let parts = match self.kind(ty) {
            TyKind::Record { union: false, fields } => self.db.types.list(fields).to_vec(),
            _ => {
                let ty = self.show(ty);
                self.error(at, BodyErrorKind::ValuesNeedTuple { ty });
                return None;
            }
        };
        if !has_all(self, parts.len()) {
            return None;
        }
        let mut out = Vec::with_capacity(parts.len());
        for (index, ((_, own), (_, part))) in parts.into_iter().zip(taken).enumerate() {
            let value = self.node(Kind::Field { base: node, index: index as u32 }, own, at);
            out.push(self.coerce(value, part.ty));
        }
        Some(out)
    }

    // ---------------------------------------------------------------------
    // What is left for run time

    /// Makes a constant of each part that code reads of a value which exists only at
    /// compile time, and of each call that takes or gives one (spec 5.6.4, 5.6.5). Any
    /// other use of one is an error, but in code that runs at compile time itself.
    pub fn check_run_time(&mut self) {
        let is_any = |this: &mut Self| {
            let mut tys = (0..this.body.exprs.len()).map(|index| this.body.exprs[index].ty);
            tys.any(|ty| this.db.is_comptime_only(ty))
        };
        if self.outside.is_some() || runs_at_comptime(self.db, self.def) {
            return;
        }
        self.locals_run();
        if !is_any(self) {
            return;
        }
        let mut left: Vec<Node> = self.body.root.into_iter().collect();
        while let Some(node) = left.pop() {
            let mut children = Vec::new();
            match self.body[node].kind {
                Kind::Comptime(_) => {}
                Kind::Closure(index) => children.extend(self.body.closures[index as usize].body),
                ref kind => kind.each_child(&mut |child| children.push(child)),
            }
            if self.is_only_comptime(node) {
                self.only_comptime(node, "");
                continue;
            }
            if children.iter().any(|&child| self.is_only_comptime(child)) && self.reads_part(node) {
                let whole = self.body[node].clone();
                let (ty, span) = (whole.ty, whole.span);
                let whole = self.node(whole.kind, ty, span);
                if self.body.overloaded.remove(&node) {
                    self.body.overloaded.insert(whole);
                }
                self.body[node] = super::tree::Expr { kind: Kind::Comptime(whole), ty, span };
                continue;
            }
            let hint = match self.body[node].kind {
                Kind::For { .. } => "; `comptime for` goes through an array or a slice of them",
                Kind::Match { .. } => "; `comptime match` takes it apart",
                Kind::Block { ref stmts, .. } if stmts.iter().any(|stmt| matches!(stmt, Stmt::Let { .. })) => {
                    "; give it a name by `comptime name := ...`"
                }
                _ => "",
            };
            for child in children {
                match self.is_only_comptime(child) {
                    true => self.only_comptime(child, hint),
                    false => left.push(child),
                }
            }
        }
    }

    /// No local holds a value that exists only at compile time, but for one of a
    /// `comptime` expression. One with a value is reported where that is.
    fn locals_run(&mut self) {
        for index in 0..self.body.locals.len() {
            let local = self.body.locals[index];
            if !local.late || !self.db.is_comptime_only(local.ty) {
                continue;
            }
            let at = local.name.span;
            let mut exprs = self.body.exprs.iter();
            if exprs.any(|expr| matches!(expr.kind, Kind::Comptime(_)) && within(at, expr.span)) {
                continue;
            }
            let kind = BodyErrorKind::OnlyComptime { ty: self.show(local.ty), hint: "" };
            self.error(at, kind);
        }
    }

    fn is_only_comptime(&mut self, node: Node) -> bool {
        let ty = self.body[node].ty;
        self.db.is_comptime_only(ty)
    }

    fn only_comptime(&mut self, node: Node, hint: &'static str) {
        let kind = BodyErrorKind::OnlyComptime { ty: self.show(self.body[node].ty), hint };
        self.error(self.body[node].span, kind);
    }

    /// Whether `node` reads a part of what is directly in it, or calls something with
    /// it.
    fn reads_part(&self, node: Node) -> bool {
        matches!(
            self.body[node].kind,
            Kind::Field { .. }
                | Kind::Payload { .. }
                | Kind::Index { .. }
                | Kind::Slice { .. }
                | Kind::Deref(_)
                | Kind::OptValue(_)
                | Kind::OptChain { .. }
                | Kind::Unary { .. }
                | Kind::Binary { .. }
                | Kind::Cast(_)
                | Kind::Call { .. }
                | Kind::CallValue { .. }
                | Kind::CallTrait { .. }
                | Kind::Special { .. }
        )
    }
}
