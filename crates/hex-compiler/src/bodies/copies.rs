//! What is checked and written out several times: the body of a `comptime for`, once
//! for each item (spec 7.5.4), and the arm of a `comptime` pattern, once for each
//! value or variant (9.12.16).
//!
//! In each copy the name of the item, or of the tag, stands for a constant that holds
//! it, and every local that the copy declares is one of its own.

use hex_syntax::{
    ast::{Ast, Block, ExprId, FieldPat, MatchArm, PatId, PatKind},
    index::Idx,
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Loop, Want,
    coerce::Join,
    places::Part,
    tree::{self, Arm, Deciding, FnRef, Kind, Names, Node, Stands},
};
use crate::{
    diagnostics::{Diagnostic, DiagnosticKind, Reported, Severity},
    eval::Spot,
    made::Known,
    resolve::{LocalId, PatRes},
    types::{
        ty::{Arg, Field, TyId, TyKind},
        values,
    },
};

/// How many copies one body may have (spec 12.5.8).
const MOST_COPIES: usize = 65_536;

/// The pattern of an arm that is written out for each value or variant.
#[derive(Clone, Copy)]
pub struct Copied {
    /// The name of the value, or of the tag.
    tag: PatId,
    /// The pattern of the payload, in `.{ comptime t: p }`.
    payload: Option<PatId>,
}

/// What `pat` is when it is a `comptime` pattern.
pub fn copied_arm(ast: &Ast, pat: PatId) -> Option<Copied> {
    match ast[pat].kind {
        PatKind::Comptime(_) => Some(Copied { tag: pat, payload: None }),
        PatKind::Struct { fields, .. } => match ast.list(fields).first() {
            Some(&FieldPat::Comptime { tag, pat }) => Some(Copied { tag, payload: Some(pat) }),
            _ => None,
        },
        _ => None,
    }
}

/// The values that a `comptime for` goes through.
enum Items {
    /// So many of one type, one after the other.
    Elems { first: Spot, len: u64, ty: TyId },
    /// Numbers, from the first to before the second.
    Numbers { start: i128, end: i128, ty: TyId },
}

impl Items {
    fn len(&self) -> u64 {
        match *self {
            Items::Elems { len, .. } => len,
            // As many as fit are more than may be.
            Items::Numbers { start, end, .. } => u64::try_from(end - start).unwrap_or(0),
        }
    }
}

impl Checker<'_> {
    /// Whether the body may have `more` copies, which is reported at `span` when not.
    fn may_copy(&mut self, more: u64, span: Span) -> bool {
        let count = self.body.copies.saturating_add(more as usize);
        if count > MOST_COPIES {
            self.error(span, BodyErrorKind::TooManyCopies { most: MOST_COPIES });
            return false;
        }
        self.body.copies = count;
        true
    }

    /// Gives each of `declared`, names of the source, a local of its own from here on.
    fn renew(&mut self, declared: &[LocalId]) {
        for &name in declared {
            let own = self.body.locals[self.local(name).index()];
            let ty = self.fresh();
            self.body.locals.push(tree::Local { ty, closure: None, ..own });
            let new = LocalId::from_index(self.body.locals.len() - 1);
            Names::make_mut(&mut self.names).insert(name, Stands::Local(new));
        }
    }

    /// Runs `copy` for each of `items`, with the name that `pat` binds standing for
    /// it. `own` are the parts that declare the locals of a copy. After a copy with an
    /// error the others would have it too.
    fn each_copy(&mut self, items: Vec<FnRef>, pat: PatId, own: &[Span], mut copy: impl FnMut(&mut Self, usize)) {
        let name = match self.res.pats.get(&pat) {
            Some(&PatRes::Binding(name)) => Some(name),
            _ => None,
        };
        let declared: Vec<LocalId> = own.iter().flat_map(|&part| self.names_in(part)).collect();
        let names = self.names.clone();
        let count = |this: &Self| this.body.diagnostics.len();
        let before = count(self);
        for (index, item) in items.into_iter().enumerate() {
            if index > 0 {
                self.renew(&declared);
            }
            if let Some(name) = name {
                let own = self.local(name);
                self.body.locals[own.index()].ty = self.void();
                Names::make_mut(&mut self.names).insert(name, Stands::Value(item));
            }
            copy(self, index);
            self.names = names.clone();
            if Reported::earlier(&self.body.diagnostics[before..]).is_some() {
                self.note_item(before, name, item, index);
                break;
            }
        }
    }

    /// Adds what `name` stands for to each error from `before` on, which are in the copy
    /// for `item`, the one at `index`.
    fn note_item(&mut self, before: usize, name: Option<LocalId>, item: FnRef, index: usize) {
        let Some(name) = name else { return };
        let ty = self.value_ty(item);
        let spot = self.computed(item).map(Spot::from);
        let shown = match (spot, self.kind(ty)) {
            (Some(spot), TyKind::Type(_)) => {
                let ty = self.db.type_at(spot);
                format!("`{}`", self.db.show(ty))
            }
            (Some(spot), TyKind::Module) => format!("`{}`", self.db.path(self.db.module_at(spot))),
            (Some(spot), TyKind::Named { def, .. }) if matches!(self.db.core_name(def), Some("Field" | "Decl")) => {
                let name = Field::Named(self.db.interner.intern("name"));
                match self.db.part_at(spot, ty, name) {
                    Some((name, _)) => format!("the `{}` `{}`", self.db.name_of(def), self.db.text_at(name)),
                    None => return,
                }
            }
            (Some(spot), _) => match (self.db.known_at(spot, ty), values::tags(self.db, ty)) {
                (Some(value), Some(tags)) => {
                    let tag = tags.iter().find(|tag| tag.value == value);
                    tag.map_or(String::new(), |tag| format!("`.{}`", self.db.text(tag.name)))
                }
                (Some(value), None) if self.kind(ty) == TyKind::Bool => format!("`{}`", value != 0),
                (Some(value), None) if self.kind(ty) != TyKind::Char => format!("`{value}`"),
                _ => format!("item {}, counted from 0", index),
            },
            (None, _) => return,
        };
        let name = self.db.text(self.res.locals[name.index()].name.name);
        let text = format!("here `{name}` is {shown}");
        let found = self.body.diagnostics.split_off(before);
        for error in found {
            let note = (error.severity() == Severity::Error)
                .then(|| Diagnostic { kind: DiagnosticKind::Note(text.clone()), ..error });
            self.body.diagnostics.push(error);
            self.body.diagnostics.extend(note);
        }
    }

    // ---------------------------------------------------------------------
    // `comptime for`

    /// `expr`, a `comptime` before the `for` that is `operand`, with its pattern and
    /// its items.
    pub fn comptime_for(&mut self, expr: ExprId, operand: ExprId, (pat, iter): (PatId, ExprId), span: Span) -> Node {
        let is_name = match self.parsed.ast[pat].kind {
            PatKind::Wild => true,
            PatKind::Bind { mutable, .. } => !mutable && matches!(self.res.pats.get(&pat), Some(PatRes::Binding(_))),
            _ => false,
        };
        if !is_name {
            self.skip(span);
            return self.fail(self.parsed.ast[pat].span, BodyErrorKind::ComptimeForName);
        }
        let at = self.span(iter);
        let Some(items) = self.value(at, |inner| inner.expr(iter, Want::Nothing)) else {
            self.skip(span);
            return self.failed_here(span);
        };
        if !self.has_items(items) {
            self.skip(span);
            let ty = self.value_ty(items);
            let ty = self.show(ty);
            return self.fail(at, BodyErrorKind::NoItems { ty });
        }
        let mut deciding = Deciding::For(items);
        let on = self.open_in(&mut deciding);
        if on.is_empty() {
            return self.taken(operand, deciding, Want::Nothing, span);
        }
        let void = self.void();
        self.vary(expr, deciding, on, Some(void), span)
    }

    /// Whether a `comptime for` goes through a value of the type that `of` has.
    fn has_items(&mut self, of: FnRef) -> bool {
        let ty = self.value_ty(of);
        let ty = self.behind_refs(ty);
        match self.kind(ty) {
            TyKind::Array(..) | TyKind::Slice(_) => true,
            TyKind::Named { def, args } if matches!(self.db.core_name(def), Some("Range" | "RangeInclusive")) => {
                match self.db.types.at(args, 0) {
                    Arg::Ty(ty) => matches!(self.kind(ty), TyKind::Int { .. } | TyKind::Size { .. }),
                    _ => false,
                }
            }
            // Its arguments tell.
            TyKind::Param(_) | TyKind::Assoc { .. } => self.is_open(of),
            _ => false,
        }
    }

    /// The items of the value `of`, which has them.
    fn items(&mut self, of: FnRef) -> Option<Items> {
        let mut ty = self.value_ty(of);
        let mut spot = Spot::from(self.computed(of)?);
        let mut len = 0;
        while let TyKind::Ref { to, .. } = self.kind(ty) {
            (spot, len) = self.db.behind(spot);
            ty = self.shallow(to);
        }
        match self.kind(ty) {
            TyKind::Slice(ty) => Some(Items::Elems { first: spot, len, ty }),
            TyKind::Array(elem, len) => {
                let len = self.db.types.value(len).as_constant()?;
                Some(Items::Elems { first: spot, len: len as u64, ty: elem })
            }
            TyKind::Named { def, .. } => {
                let (start, own) = self.bound(spot, ty, "start")?;
                let (end, _) = self.bound(spot, ty, "end")?;
                let is_whole = self.db.core_name(def) == Some("RangeInclusive");
                Some(Items::Numbers { start, end: end + i128::from(is_whole), ty: own })
            }
            _ => None,
        }
    }

    /// The field `name` of the range at `spot`, with its type.
    fn bound(&mut self, spot: Spot, ty: TyId, name: &str) -> Option<(i128, TyId)> {
        let name = Field::Named(self.db.interner.intern(name));
        let (spot, ty) = self.db.part_at(spot, ty, name)?;
        Some((self.db.known_at(spot, ty)?, ty))
    }

    /// A constant that holds what is at `spot`, of the type `ty`.
    pub fn constant_at(&mut self, spot: Spot, ty: TyId, span: Span) -> Option<FnRef> {
        let known = match self.db.known_at(spot, ty) {
            Some(number) => Known::Number(number),
            None => Known::Data(self.db.data_at(spot, ty)?),
        };
        Some(self.db.make_known(self.def, span, ty, known))
    }

    /// The constants for the elements of `of`, an array, a slice, or a tuple, at
    /// `span`. `None` when it is none of them.
    pub fn elements_of(&mut self, of: FnRef, span: Span) -> Option<Vec<FnRef>> {
        let ty = self.value_ty(of);
        if let TyKind::Record { union: false, fields } = self.kind(ty) {
            let spot = Spot::from(self.computed(of)?);
            let fields = self.db.types.list(fields).to_vec();
            let found = fields.into_iter().map(|(name, _)| {
                let (spot, ty) = self.db.part_at(spot, ty, name)?;
                self.constant_at(spot, ty, span)
            });
            return found.collect();
        }
        let ty = self.behind_refs(ty);
        if !matches!(self.kind(ty), TyKind::Array(..) | TyKind::Slice(_)) {
            return None;
        }
        let items = self.items(of)?;
        self.item_constants(items, span)
    }

    fn item_constants(&mut self, items: Items, span: Span) -> Option<Vec<FnRef>> {
        match items {
            Items::Elems { first, len, ty } => {
                let size = self.db.layout(ty).ok()?.size;
                let spots = (0..len).map(|index| first.plus(index * size));
                spots.map(|spot| self.constant_at(spot, ty, span)).collect()
            }
            Items::Numbers { start, end, ty } => {
                let known = (start..end).map(Known::Number);
                Some(
                    known
                        .map(|known| self.db.make_known(self.def, span, ty, known))
                        .collect(),
                )
            }
        }
    }

    /// The copies of `body`, one for each item of `of`, which `pat` names.
    pub fn copied(&mut self, id: ExprId, of: FnRef, pat: PatId, body: &Block, span: Span) -> Node {
        let at = self.parsed.ast[pat].span;
        let found = self.items(of).filter(|items| self.may_copy(items.len(), span));
        let Some(items) = found.and_then(|items| self.item_constants(items, at)) else {
            self.skip(span);
            return self.failed_here(span);
        };
        // The items between the two were computed on their own.
        let own = [at, body.span];
        if items.is_empty() {
            own.into_iter().for_each(|part| self.skip(part));
        }
        let void = self.void();
        let mut copies = Vec::with_capacity(items.len());
        self.each_copy(items, pat, &own, |this, _| {
            this.loops.insert(id, Loop { values: None });
            let copy = this.block(body, false, Want::To(void));
            this.loops.remove(&id);
            copies.push(this.coerce(copy, void));
        });
        self.node(Kind::Copies { id, copies }, void, span)
    }

    // ---------------------------------------------------------------------
    // `comptime` patterns

    /// The parameters that it depends on which copies a `match` on `value` with `arms`
    /// has. A type whose variants are known has the same for all arguments.
    pub fn arms_vary(&mut self, value: Node, arms: &[MatchArm]) -> Vec<u32> {
        let parsed = self.parsed.clone();
        if !arms.iter().any(|arm| copied_arm(&parsed.ast, arm.pat).is_some()) {
            return Vec::new();
        }
        let ty = self.behind_refs(self.body[value].ty);
        self.asked_of(None, ty)
    }

    /// Adds the copies of `arm`, whose pattern is `copied`, to `out`.
    pub fn arm_copies(
        &mut self,
        copied: Copied,
        arm: MatchArm,
        value: Node,
        join: &mut Join,
        out: &mut Vec<Arm>,
        want: Want,
    ) {
        let parsed = self.parsed.clone();
        let at = parsed.ast[arm.pat].span;
        let around = Span::new(at.start, self.span(arm.body).end);
        let ty = self.body[value].ty;
        let mut whole = self.known(ty, self.body[value].span);
        while let TyKind::Ref { to, .. } = self.kind(whole) {
            whole = self.known(to, self.body[value].span);
        }
        let mut tags = match self.is_error(whole) {
            true => None,
            false => self.tags_of(whole, copied, at),
        };
        if let Some(tags) = &mut tags {
            tags.retain(|&(index, ..)| !self.covers(out, whole, index));
        }
        let Some(tags) = tags.filter(|tags| self.may_copy(tags.len() as u64, at)) else {
            self.skip(around);
            out.push(self.failed_arm(at));
            return;
        };
        if tags.is_empty() {
            self.skip(around);
        }
        let mut items = Vec::with_capacity(tags.len());
        for &(_, number, tag_ty) in &tags {
            items.push(self.db.make_known(self.def, at, tag_ty, Known::Number(number)));
        }
        let parts = self.parts(whole).map_or(Vec::new(), |parts| parts.fields);
        let count = out.len() + tags.len();
        self.each_copy(items, copied.tag, &[around], |this, copy| {
            let index = tags[copy].0;
            let pat = this.matched_by(value, |this| this.copied_pattern(copied, ty, index, &parts, at));
            let bool_ty = this.bool();
            let guard = arm.guard.map(|guard| this.expr(guard, Want::To(bool_ty)));
            let body = this.branch(join, arm.body, want);
            out.push(Arm { pat, guard, body });
        });
        if out.len() < count {
            // The copies after one with an error are not missing.
            out.push(self.failed_arm(at));
        }
    }

    /// An arm that stands in for those which an error kept from being written out.
    fn failed_arm(&mut self, span: Span) -> Arm {
        let body = self.failed_here(span);
        let pat = self.pat(tree::PatKind::Error, self.body[body].ty, span);
        Arm { pat, guard: None, body }
    }

    /// The pattern of the copy for the variant `index`, or for a `bool`, that number,
    /// of a value of the type `ty`, whose variants are `parts`.
    fn copied_pattern(&mut self, copied: Copied, ty: TyId, index: u32, parts: &[Part], span: Span) -> tree::PatNode {
        self.behind(ty, None, span, |this, ty, mode| {
            let kind = match (copied.payload, parts.get(index as usize)) {
                (Some(payload), Some(part)) => {
                    let payload = Some(this.pattern_in(payload, part.ty, mode));
                    tree::PatKind::Union { variant: index, payload }
                }
                (None, Some(_)) => tree::PatKind::Union { variant: index, payload: None },
                (_, None) => tree::PatKind::Value(index.into()),
            };
            this.pat(kind, ty, span)
        })
    }

    /// What `copied` is written out for on a value of the type `ty`: the index of each
    /// variant, the number that its tag is, and the type of that tag. `None` when it is
    /// not for such a type, which is reported.
    fn tags_of(&mut self, ty: TyId, copied: Copied, span: Span) -> Option<Vec<(u32, i128, TyId)>> {
        let own = values::tags(self.db, ty);
        let is_bool = self.kind(ty) == TyKind::Bool;
        let hint = match (copied.payload, own) {
            (None, _) if is_bool => return Some(vec![(0, 0, ty), (1, 1, ty)]),
            (None, Some(tags)) => {
                let numbers = tags.into_iter().enumerate();
                return Some(numbers.map(|(index, tag)| (index as u32, tag.value, ty)).collect());
            }
            (Some(_), _) if self.is_union(ty) => {
                let (count, tag_ty) = self.tag_ty(ty);
                return Some((0..count).map(|index| (index, index.into(), tag_ty)).collect());
            }
            (Some(_), _) if is_bool => "; write `comptime t`",
            (None, _) if self.is_union(ty) => " with payloads; write `.{ comptime t: x }`",
            (None, _) if matches!(self.kind(ty), TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Char) => {
                "; match the values that are needed"
            }
            _ => "",
        };
        let ty = self.show(ty);
        self.error(span, BodyErrorKind::ComptimePatternType { ty, hint });
        None
    }

    /// How many variants the union `ty` has, and the type of its tag: the anonymous
    /// union of the same variants, each `void` (spec 7.7.13).
    pub fn tag_ty(&mut self, ty: TyId) -> (u32, TyId) {
        let void = self.void();
        let parts = self.parts(ty).map_or(Vec::new(), |parts| parts.fields);
        let variants: Vec<(Field, TyId)> = parts.iter().map(|part| (part.name, void)).collect();
        let fields = self.db.types.list_of(&variants);
        (
            variants.len() as u32,
            self.intern(TyKind::Record { union: true, fields }),
        )
    }
}
