//! Spreads and tuple slices (spec 9.7.9, 9.8.5, 9.9.4).
//!
//! `...t` among a call's arguments or a literal's positional fields
//! stands for the elements of the tuple `t`, in order, and `t[a..b]` is a
//! new tuple of some of them. Both read each element as `t.i` reads it: a
//! `Copy` element is copied and any other moved.
//!
//! `t` is evaluated once, where it is written. When it is a place that
//! reading has no effect on, such as a local, a field of one or what a
//! local reference points at, each element is read from the place itself,
//! so moving one element out of a local leaves the others in it. Any
//! other `t` is evaluated into a local of the checker's own, and every
//! value written before it in the list is evaluated into one first, so
//! the order the source gives is kept. The checked list then comes with
//! the statements that bind those locals (`with_prelude`).
//!
//! A spread whose tuple type depends on generic parameters is checked for
//! each instance, once its type, and so its number of elements, is known.

use super::Checker;
use crate::{
    diagnostics::Reported,
    sema::{
        errors::SemaErrorKind,
        infer::VarKind,
        thir::{FieldInit as TFieldInit, TExprId, TExprKind, TLocal, TStmt},
        ty::{Field, Prim, TyId, TyKind},
    },
    syntax::ast::{ExprId, ExprKind},
};

/// One value of a call's arguments or of a literal's positional fields,
/// once spreads are expanded.
#[derive(Clone, Copy, Debug)]
pub(super) enum Item {
    /// An expression written in the list.
    Written(ExprId),
    /// Element `index` of spread `spread` of the list.
    Element { spread: usize, index: u32 },
}

/// The tuple of one `...t`, checked.
#[derive(Clone, Debug)]
pub(super) struct Spread {
    /// The `...t` expression, for diagnostics.
    pub expr: ExprId,
    /// `t`.
    pub node: TExprId,
    /// The types of the tuple's elements.
    pub elems: Vec<TyId>,
    /// Whether `t` is a place each element can be read from directly.
    pub place: bool,
    /// The position in the list of its first element, or of the value
    /// after it when it has none.
    pub at: usize,
}

/// A list of values with its spreads expanded.
#[derive(Clone, Debug, Default)]
pub(super) struct Items {
    pub items: Vec<Item>,
    pub spreads: Vec<Spread>,
}

impl Items {
    /// A list with no spreads.
    pub(super) fn written(list: &[ExprId]) -> Items {
        Items {
            items: list.iter().map(|&expr| Item::Written(expr)).collect(),
            spreads: Vec::new(),
        }
    }
}

impl Checker<'_> {
    /// `list` with each `...t` replaced by the elements of `t`, whose
    /// tuple is checked now. `None` when a tuple's type depends on generic
    /// parameters, so the list is checked for each instance; the error is
    /// the proof for a spread of something that is not a tuple.
    pub(super) fn expand(&mut self, list: &[ExprId]) -> Result<Option<Items>, Reported> {
        let ast = self.ast();
        let mut out = Items::default();
        let mut per_instance = false;
        let mut failed = None;
        for &expr in list {
            let ExprKind::Spread(operand) = ast.ast[expr].kind else {
                out.items.push(Item::Written(expr));
                continue;
            };
            let outer = self.spread_operand.replace(operand);
            let node = self.expr(operand, None);
            self.spread_operand = outer;
            // A tuple checked for each instance, such as a range of a tuple
            // of generic type, makes the list one too.
            if matches!(self.out[node].kind, TExprKind::Deferred(_)) {
                per_instance = true;
                continue;
            }
            let ty = self.resolved(self.ty_of(node));
            let elems = match self.tuple_elems(ty) {
                Some(elems) => elems,
                None => {
                    match self.known_kind(ty) {
                        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } if self.inst.is_none() => {
                            per_instance = true;
                        }
                        TyKind::Error(reported) => failed = Some(reported),
                        TyKind::Var(_, VarKind::Any) => {
                            failed = Some(self.reject(operand, SemaErrorKind::TypeAnnotationsNeeded));
                        }
                        _ => {
                            let found = self.show(ty);
                            failed = Some(self.reject(operand, SemaErrorKind::SpreadNotTuple { found }));
                        }
                    }
                    continue;
                }
            };
            let spread = out.spreads.len();
            let place = self.pure_place(node);
            let at = out.items.len();
            out.items
                .extend((0..elems.len()).map(|index| Item::Element { spread, index: index as u32 }));
            out.spreads.push(Spread { expr, node, elems, place, at });
        }
        match (failed, per_instance) {
            (Some(reported), _) => Err(reported),
            (None, true) => Ok(None),
            (None, false) => Ok(Some(out)),
        }
    }

    /// Reports each `...t` in `list`, where no spread may be, checking its
    /// tuple loosely; the proof when there was one.
    pub(super) fn refuse_spreads(&mut self, list: &[ExprId]) -> Option<Reported> {
        let ast = self.ast();
        let mut found = None;
        for &expr in list {
            if let ExprKind::Spread(operand) = ast.ast[expr].kind {
                self.expr(operand, None);
                found = Some(self.reject(expr, SemaErrorKind::SpreadHere));
            }
        }
        found
    }

    /// The written values of `items`, checked loosely: their parameters
    /// are unknown. Spread tuples were checked when the list was expanded.
    pub(super) fn items_loosely(&mut self, items: &Items) {
        for item in &items.items {
            if let Item::Written(expr) = *item {
                self.expr(expr, None);
            }
        }
    }

    /// The value of each of `items` as a value of the type at its position
    /// in `params`, of which there are as many, in order, with the
    /// statements that must run before them.
    pub(super) fn check_items(&mut self, params: &[TyId], items: &Items) -> (Vec<TExprId>, Vec<TStmt>) {
        // Every value before the last tuple bound to a local is bound to
        // one too, so it is evaluated before that tuple.
        let last_bound = items
            .spreads
            .iter()
            .filter(|spread| !spread.place)
            .map(|spread| spread.at)
            .max();
        let mut prelude = Vec::new();
        let mut bound: Vec<Option<TLocal>> = vec![None; items.spreads.len()];
        let mut out = Vec::with_capacity(items.items.len());
        for position in 0..=items.items.len() {
            for (index, spread) in items.spreads.iter().enumerate() {
                if (spread.at != position) || spread.place {
                    continue;
                }
                match spread.elems.is_empty() {
                    // A tuple with no elements is still evaluated.
                    true => prelude.push(TStmt::Expr(spread.node)),
                    false => {
                        let (stmt, local) = self.bind_temp(spread.node);
                        prelude.push(stmt);
                        bound[index] = Some(local);
                    }
                }
            }
            let (Some(&item), Some(&param)) = (items.items.get(position), params.get(position)) else { break };
            let node = match item {
                Item::Written(expr) => {
                    let node = self.check_expr(expr, param);
                    match last_bound.is_some_and(|last| position < last) {
                        true => {
                            let (stmt, local) = self.bind_temp(node);
                            prelude.push(stmt);
                            let span = self.out[node].span;
                            self.local_node(local, span)
                        }
                        false => node,
                    }
                }
                Item::Element { spread, index } => {
                    let read = self.element(&items.spreads[spread], bound[spread], index);
                    self.coerce_to(read, param)
                }
            };
            out.push(node);
        }
        (out, prelude)
    }

    /// `node` after the statements of `prelude`, as one value.
    pub(super) fn with_prelude(&mut self, prelude: Vec<TStmt>, node: TExprId) -> TExprId {
        match prelude.is_empty() {
            true => node,
            false => self.block_node(&prelude, node),
        }
    }

    /// Element `index` of the tuple of `spread`, read from the local it is
    /// bound to, or from its place.
    fn element(&mut self, spread: &Spread, bound: Option<TLocal>, index: u32) -> TExprId {
        let span = self.span(spread.expr);
        let base = match bound {
            Some(local) => self.local_node(local, span),
            None => self.copy_place(spread.node),
        };
        let ty = spread.elems[index as usize];
        self.node(TExprKind::Field { base, index }, ty, span)
    }

    /// The element types of `ty` when it is a tuple: an anonymous struct
    /// whose fields are named by their positions.
    pub(super) fn tuple_elems(&mut self, ty: TyId) -> Option<Vec<TyId>> {
        let TyKind::Record { union: false, fields } = self.known_kind(ty) else { return None };
        let fields = self.db.types.list(fields).to_vec();
        fields
            .iter()
            .all(|(field, _)| matches!(field, Field::Index(_)))
            .then(|| fields.into_iter().map(|(_, ty)| ty).collect())
    }

    /// Whether reading `node` has no effect, so it can be read once per
    /// element: a local, a static or a constant, a field of such a place,
    /// or what such a place refers to.
    fn pure_place(&self, node: TExprId) -> bool {
        match self.out[node].kind {
            TExprKind::Local(_) | TExprKind::Static(_) | TExprKind::Const(_) => true,
            TExprKind::Field { base, .. } | TExprKind::Deref(base) => self.pure_place(base),
            _ => false,
        }
    }

    /// A new node reading the same place as `node`, a `pure_place`.
    fn copy_place(&mut self, node: TExprId) -> TExprId {
        let (ty, span) = (self.out[node].ty, self.out[node].span);
        let kind = match self.out[node].kind {
            TExprKind::Field { base, index } => TExprKind::Field { base: self.copy_place(base), index },
            TExprKind::Deref(base) => TExprKind::Deref(self.copy_place(base)),
            kind => kind,
        };
        self.node(kind, ty, span)
    }

    /// `base[start..end]` on a tuple, where `base` is the tuple's node,
    /// references looked through, and `elems` its element types: a new
    /// tuple of the elements from `start` up to `end`, bounds computed at
    /// compile time (spec 9.7.9).
    pub(super) fn tuple_slice(
        &mut self,
        expr: ExprId,
        base: TExprId,
        elems: &[TyId],
        (start, end): (Option<ExprId>, Option<ExprId>),
        is_count: bool,
        inclusive: bool,
    ) -> TExprId {
        let span = self.span(expr);
        let mut bounds = [None, None];
        for (slot, bound) in bounds.iter_mut().zip([start, end]) {
            let Some(bound) = bound else { continue };
            match self.slice_bound(bound) {
                Ok(Some(value)) => *slot = Some(value),
                Ok(None) => {
                    let ty = self.fresh();
                    return self.deferred(expr, ty);
                }
                Err(reported) => return self.error_node(span, reported),
            }
        }
        let len = elems.len() as i128;
        let from = bounds[0].unwrap_or(0);
        let to = match (bounds[1], is_count, inclusive) {
            (None, _, _) => len,
            (Some(count), true, _) => from.saturating_add(count),
            (Some(last), false, true) => last.saturating_add(1),
            (Some(end), false, false) => end,
        };
        if (from < 0) || (to > len) || (from > to) {
            return self.fail(
                expr,
                SemaErrorKind::TupleSliceBounds { start: from, end: to, len: elems.len() },
            );
        }
        let (from, to) = (from as usize, to as usize);
        let spread = Spread {
            expr,
            node: base,
            elems: elems.to_vec(),
            place: self.pure_place(base),
            at: 0,
        };
        let mut prelude = Vec::new();
        let bound = match spread.place {
            true => None,
            false => {
                let (stmt, local) = self.bind_temp(base);
                prelude.push(stmt);
                Some(local)
            }
        };
        let mut fields = Vec::with_capacity(to - from);
        let mut values = Vec::with_capacity(to - from);
        for (position, index) in (from..to).enumerate() {
            let value = self.element(&spread, bound, index as u32);
            fields.push((Field::Index(position as u32), elems[index]));
            values.push(TFieldInit { index: position as u32, value });
        }
        let fields = self.db.types.intern_list(&fields);
        let ty = self.intern(TyKind::Record { union: false, fields });
        let values = self.list(&values);
        let node = self.node_at(expr, TExprKind::Struct { fields: values }, ty);
        self.with_prelude(prelude, node)
    }

    /// A bound of a tuple slice, an `int` computed at compile time: `None`
    /// when it depends on generic parameters.
    fn slice_bound(&mut self, bound: ExprId) -> Result<Option<i128>, Reported> {
        let int = self.prim(Prim::I64);
        let key = self.comptime_key(bound, Some(int))?;
        self.comptime_typed(key)?;
        if self.depends(key) {
            return Ok(None);
        }
        let value = self.compute(key)?;
        let span = self.span(bound);
        match self.db.statics.get(value).word_in(0, 0, 8) {
            Some(word) => Ok(Some(i128::from(word as i64))),
            None => Err(self.internal(span, "an `int` computed at compile time holds no value")),
        }
    }
}
