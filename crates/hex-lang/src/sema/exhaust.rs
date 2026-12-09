//! Exhaustiveness: whether a list of patterns matches every value of a
//! type, and if not, an example of a value it misses, for the message.
//!
//! The method is the usual one for ML-style patterns. Each pattern is
//! reduced to constructors with sub-patterns: `true`, `null`, `x!`, an enum
//! variant, a union variant, or a struct as one constructor holding its
//! fields. A type with a known, finite set of constructors (`bool`,
//! optionals, enums and unions) is covered when every constructor is,
//! recursively.
//!
//! Integers and characters are covered exactly (spec 9.11.2): a literal or
//! a constant is a range of one value, and `lo..hi` a range of many. Where
//! a column of such a type is examined, its domain (every value of the
//! type, and for `char` the scalar values, without the surrogates) is cut
//! into segments at the bounds of the ranges the rows start with, so each
//! segment lies wholly inside or wholly outside each range. The segments
//! are that column's constructors. Floats and strings have too many values
//! to list, so only a pattern that matches anything covers them.
//!
//! The question asked is "is the wildcard useful after these rows?": if
//! some value gets past every row, the wildcard would match it, and that
//! value is the example.

use crate::{
    comptime::InType,
    db::Db,
    sema::{
        items::AdtKind,
        subst::Subst,
        thir::{TExprId, TExprKind, TPatId, TPatKind, Thir},
        ty::{Field, Prim, TyId, TyKind},
    },
    syntax::ast::Lit,
};

/// A constructor: one way a value of a type can be built.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ctor {
    Bool(bool),
    Null,
    Present,
    /// An enum variant, by position.
    Variant(u32),
    /// A union variant: the field present, by position.
    Field(u32),
    /// The one constructor of a struct, or of a reference, which patterns
    /// look through.
    Single,
    /// The integers or characters from the first value to the second,
    /// both included, as scalar values for `char`.
    Range(i128, i128),
    /// A literal, range or constant of a type with too many values to
    /// list, or whose value is not known here. Such a pattern never covers
    /// its type, so which value it is does not matter here.
    Lit,
}

impl Ctor {
    /// Whether a row starting with `self` matches every value a column
    /// built by `other` holds.
    fn covers(&self, other: &Ctor) -> bool {
        match (self, other) {
            (Ctor::Range(lo, hi), Ctor::Range(a, b)) => (lo <= a) && (b <= hi),
            _ => self == other,
        }
    }
}

/// A pattern reduced to constructors.
#[derive(Clone, Debug)]
enum Pat {
    Wild,
    Ctor(Ctor, Vec<Pat>),
    Or(Vec<Pat>),
}

/// Rows of patterns, each `width` long: one pattern per column being
/// examined. Rows are added only through `Cx::push`, which keeps the width.
struct Matrix {
    width: usize,
    rows: Vec<Vec<Pat>>,
}

impl Matrix {
    fn new(width: usize) -> Matrix {
        Matrix { width, rows: Vec::new() }
    }

    /// Each row's first pattern and the rest. Every row has one when the
    /// width is not zero, since rows are as wide as the matrix.
    fn heads(&self) -> impl Iterator<Item = (&Pat, &[Pat])> {
        self.rows.iter().filter_map(|row| row.split_first())
    }
}

/// An example of a value that `pats` all miss, written as a pattern, or
/// `None` when every value of `ty` matches one of them. `ty` must be fully
/// resolved. The error says what is inconsistent when the patterns do not
/// have the shape of `ty`, which checking them should have made them have.
pub fn missing(db: &mut Db, thir: &Thir, pats: &[TPatId], ty: TyId) -> Result<Option<String>, &'static str> {
    // An erroneous or unknown type is reported where it is made.
    if db.types.contains_error(ty) || db.types.contains_var(ty) {
        return Ok(None);
    }
    let mut cx = Cx { db, thir, broken: None };
    let mut rows = Matrix::new(1);
    for &pat in pats {
        let row = vec![cx.lower(pat, ty)];
        cx.push(&mut rows, row);
    }
    let witness = cx.useful(&rows, &[Pat::Wild], &[ty]);
    let shown = match witness.as_deref() {
        Some([first]) => Some(cx.show(first, ty)),
        Some(_) => {
            cx.broke("an example of a missed value has more than one column");
            None
        }
        None => None,
    };
    match cx.broken {
        Some(what) => Err(what),
        None => Ok(shown),
    }
}

struct Cx<'a> {
    db: &'a mut Db,
    thir: &'a Thir,
    /// What was found inconsistent, if anything: the answer is then not
    /// trusted, and `missing` gives this instead.
    broken: Option<&'static str>,
}

impl Cx<'_> {
    /// Records that `what` is inconsistent; the first such stays.
    fn broke(&mut self, what: &'static str) {
        self.broken.get_or_insert(what);
    }

    /// Adds `row` to `matrix` when it is as wide as the matrix.
    fn push(&mut self, matrix: &mut Matrix, row: Vec<Pat>) {
        match row.len() == matrix.width {
            true => matrix.rows.push(row),
            false => self.broke("a row of patterns is not as wide as its matrix"),
        }
    }

    // ---------------------------------------------------------------------
    // Reducing patterns

    /// `pat` as constructors, for a value of type `ty`. The types come from
    /// `ty`, resolved, rather than from the pattern, whose type may still
    /// hold inference variables.
    fn lower(&mut self, pat: TPatId, ty: TyId) -> Pat {
        crate::stack::deep(|| {
            // A part of an erroneous or unknown type is reported where it is
            // made, and any value of it is taken as matched.
            if matches!(self.db.types.kind(ty), TyKind::Error(_) | TyKind::Var(..)) {
                return Pat::Wild;
            }
            match self.thir[pat].kind {
                TPatKind::Wild | TPatKind::Bind { .. } | TPatKind::Error(_) => Pat::Wild,
                TPatKind::Or(alternatives) => Pat::Or(
                    self.thir
                        .list(alternatives)
                        .iter()
                        .map(|&a| self.lower(a, ty))
                        .collect(),
                ),
                TPatKind::Deref(inner) => match self.db.types.kind(ty) {
                    TyKind::Ref { to, .. } => Pat::Ctor(Ctor::Single, vec![self.lower(inner, to)]),
                    _ => self.mismatched("a pattern looks through a reference on a value of another type"),
                },
                TPatKind::Value(value) => match self.thir[value].kind {
                    TExprKind::Lit { lit: Lit::Bool(value), .. } => Pat::Ctor(Ctor::Bool(value), Vec::new()),
                    _ => match self.scalar(value, ty) {
                        Some(v) => Pat::Ctor(Ctor::Range(v, v), Vec::new()),
                        None => Pat::Ctor(Ctor::Lit, Vec::new()),
                    },
                },
                TPatKind::Null => Pat::Ctor(Ctor::Null, Vec::new()),
                TPatKind::Range { lo, hi, inclusive } => {
                    let bounds = self.scalar(lo, ty).zip(self.scalar(hi, ty));
                    match bounds {
                        Some((lo, hi)) => {
                            let hi = match inclusive {
                                true => hi,
                                false => hi - 1,
                            };
                            match lo <= hi {
                                true => Pat::Ctor(Ctor::Range(lo, hi), Vec::new()),
                                false => Pat::Ctor(Ctor::Lit, Vec::new()),
                            }
                        }
                        None => Pat::Ctor(Ctor::Lit, Vec::new()),
                    }
                }
                TPatKind::EnumVariant(index) => Pat::Ctor(Ctor::Variant(index), Vec::new()),
                TPatKind::Present(inner) => match self.db.types.kind(ty) {
                    TyKind::Optional(inner_ty) => Pat::Ctor(Ctor::Present, vec![self.lower(inner, inner_ty)]),
                    _ => self.mismatched("a `v!` pattern is on a value that is not an optional"),
                },
                TPatKind::Struct { fields } => {
                    let Some((layout, false)) = self.fields(ty) else {
                        return self.mismatched("a struct pattern is on a value that is not a struct");
                    };
                    let mut subs = vec![Pat::Wild; layout.len()];
                    for field in self.thir.list(fields) {
                        let index = field.index as usize;
                        let (Some(&(_, field_ty)), true) = (layout.get(index), index < subs.len()) else {
                            return self.mismatched("a struct pattern names a field its type does not have");
                        };
                        subs[index] = self.lower(field.pat, field_ty);
                    }
                    Pat::Ctor(Ctor::Single, subs)
                }
                TPatKind::UnionVariant { index, payload } => {
                    let Some((layout, true)) = self.fields(ty) else {
                        return self.mismatched("a union pattern is on a value that is not a union");
                    };
                    let Some(&(_, field_ty)) = layout.get(index as usize) else {
                        return self.mismatched("a union pattern names a field its type does not have");
                    };
                    let sub = match payload {
                        Some(payload) => self.lower(payload, field_ty),
                        None => Pat::Wild,
                    };
                    Pat::Ctor(Ctor::Field(index), vec![sub])
                }
            }
        })
    }

    /// A pattern that does not have the shape of its type: recorded, and
    /// taken as matching anything.
    fn mismatched(&mut self, what: &'static str) -> Pat {
        self.broke(what);
        Pat::Wild
    }

    /// The value of the literal or constant `value` in a pattern on a value
    /// of the integer or `char` type `ty`, or `None` when `ty` is not such
    /// a type or the value is not known here.
    fn scalar(&mut self, value: TExprId, ty: TyId) -> Option<i128> {
        if !matches!(
            self.db.types.kind(ty),
            TyKind::Prim(
                Prim::U8
                    | Prim::U16
                    | Prim::U32
                    | Prim::U64
                    | Prim::I8
                    | Prim::I16
                    | Prim::I32
                    | Prim::I64
                    | Prim::Char
            )
        ) {
            return None;
        }
        match self.thir[value].kind {
            TExprKind::Lit { lit: Lit::Int(bits), negative } => match negative {
                true => Some(-i128::from(bits)),
                false => Some(i128::from(bits)),
            },
            TExprKind::Lit { lit: Lit::Char(c), .. } => Some(i128::from(u32::from(c))),
            // Exact, as a type argument holds it.
            TExprKind::Const(def) => match self.db.const_in_type(def) {
                InType::Value(v) => Some(v),
                _ => None,
            },
            _ => None,
        }
    }

    // ---------------------------------------------------------------------
    // Types

    /// Every value of the integer or `char` type `ty`, as ranges in order,
    /// or `None` for any other type.
    fn domain(&mut self, ty: TyId) -> Option<Vec<(i128, i128)>> {
        let TyKind::Prim(prim) = self.db.types.kind(ty) else { return None };
        let signed = |bits: u32| (-(1i128 << (bits - 1)), ((1i128 << (bits - 1)) - 1));
        let unsigned = |bits: u32| (0, ((1i128 << bits) - 1));
        Some(match prim {
            Prim::I8 => vec![signed(8)],
            Prim::I16 => vec![signed(16)],
            Prim::I32 => vec![signed(32)],
            Prim::I64 => vec![signed(64)],
            Prim::U8 => vec![unsigned(8)],
            Prim::U16 => vec![unsigned(16)],
            Prim::U32 => vec![unsigned(32)],
            Prim::U64 => vec![unsigned(64)],
            Prim::Char => vec![(0, 0xD7FF), (0xE000, 0x10FFFF)],
            _ => return None,
        })
    }

    /// The domain of `ty` cut at the bounds of the ranges that `rows`
    /// start with, so every segment lies wholly inside or wholly outside
    /// each of them. The segments come nearest to zero first, so the
    /// example a missed value gives is a small one, such as `0`.
    fn segments(domain: &[(i128, i128)], rows: &Matrix) -> Vec<Ctor> {
        let mut cuts: Vec<i128> = rows
            .heads()
            .filter_map(|(head, _)| match head {
                Pat::Ctor(Ctor::Range(lo, hi), _) => Some([*lo, *hi + 1]),
                _ => None,
            })
            .flatten()
            .collect();
        cuts.sort_unstable();
        cuts.dedup();
        let mut segments = Vec::new();
        for &(lo, hi) in domain {
            let mut start = lo;
            for &cut in cuts.iter().filter(|&&cut| (cut > lo) && (cut <= hi)) {
                segments.push(Ctor::Range(start, cut - 1));
                start = cut;
            }
            segments.push(Ctor::Range(start, hi));
        }
        segments.sort_by_key(|ctor| match ctor {
            Ctor::Range(lo, hi) => nearest_zero(*lo, *hi).unsigned_abs(),
            _ => 0,
        });
        segments
    }

    /// Every constructor of `ty`, or `None` when it has too many to list.
    fn ctors(&mut self, ty: TyId) -> Option<Vec<Ctor>> {
        Some(match self.db.types.kind(ty) {
            TyKind::Prim(Prim::Bool) => vec![Ctor::Bool(false), Ctor::Bool(true)],
            TyKind::Prim(Prim::Never) => Vec::new(),
            TyKind::Optional(_) => vec![Ctor::Null, Ctor::Present],
            TyKind::Ref { .. } => vec![Ctor::Single],
            TyKind::Enum { variants, .. } => (0..variants.len() as u32).map(Ctor::Variant).collect(),
            TyKind::Named { .. } | TyKind::Record { .. } => {
                let variants = self.variants(ty);
                if !variants.is_empty() || self.is_enum(ty) {
                    return Some((0..variants.len() as u32).map(Ctor::Variant).collect());
                }
                let (fields, union) = self.fields(ty)?;
                match union {
                    true => (0..fields.len() as u32).map(Ctor::Field).collect(),
                    false => vec![Ctor::Single],
                }
            }
            _ => return None,
        })
    }

    /// The types of the parts a constructor of `ty` holds, or `None` when
    /// `ty` has no such constructor.
    fn arity(&mut self, ty: TyId, ctor: &Ctor) -> Option<Vec<TyId>> {
        match (ctor, self.db.types.kind(ty)) {
            (Ctor::Present, TyKind::Optional(inner)) => Some(vec![inner]),
            (Ctor::Present, _) => None,
            (Ctor::Single, TyKind::Ref { to, .. }) => Some(vec![to]),
            (Ctor::Single, _) => match self.fields(ty)? {
                (fields, false) => Some(fields.iter().map(|&(_, t)| t).collect()),
                (_, true) => None,
            },
            (Ctor::Field(index), _) => match self.fields(ty)? {
                (fields, true) => fields.get(*index as usize).map(|&(_, t)| vec![t]),
                (_, false) => None,
            },
            (Ctor::Bool(_) | Ctor::Null | Ctor::Variant(_) | Ctor::Range(..) | Ctor::Lit, _) => Some(Vec::new()),
        }
    }

    /// `arity`, recording a constructor `ty` does not have as an
    /// inconsistency.
    fn parts(&mut self, ty: TyId, ctor: &Ctor) -> Option<Vec<TyId>> {
        let parts = self.arity(ty, ctor);
        if parts.is_none() {
            self.broke("a constructor is examined on a type that does not have it");
        }
        parts
    }

    /// The fields of a struct or union type, with its arguments filled in,
    /// and whether it is a union.
    fn fields(&mut self, ty: TyId) -> Option<(Vec<(Field, TyId)>, bool)> {
        match self.db.types.kind(ty) {
            TyKind::Named { def, args } => {
                let (fields, union) = match self.db.adt(def).kind.clone() {
                    AdtKind::Struct(fields) => (fields, false),
                    AdtKind::Union(fields) => (fields, true),
                    AdtKind::Enum { .. } => return None,
                };
                let subst = Subst::of_params(&self.db.types, def, args);
                Some((fields.iter().map(|&(f, t)| (f, subst.ty(self.db, t))).collect(), union))
            }
            TyKind::Record { union, fields } => Some((self.db.types.list(fields).to_vec(), union)),
            _ => None,
        }
    }

    fn is_enum(&mut self, ty: TyId) -> bool {
        match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => matches!(self.db.adt(def).kind, AdtKind::Enum { .. }),
            TyKind::Enum { .. } => true,
            _ => false,
        }
    }

    /// The names of the variants of an enum type, in order.
    fn variants(&mut self, ty: TyId) -> Vec<String> {
        let variants = match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => match self.db.adt(def).kind.clone() {
                AdtKind::Enum { variants, .. } => variants,
                _ => Vec::new(),
            },
            TyKind::Enum { variants, .. } => self.db.types.list(variants).to_vec(),
            _ => Vec::new(),
        };
        variants
            .iter()
            .map(|(name, _)| self.db.name(*name).to_string())
            .collect()
    }

    // ---------------------------------------------------------------------
    // Usefulness

    /// A list of values, one per column, that no row matches but `v` does,
    /// written as patterns; `None` when every value `v` matches is matched
    /// by some row. `v` and `tys` are as wide as `rows`.
    fn useful(&mut self, rows: &Matrix, v: &[Pat], tys: &[TyId]) -> Option<Vec<Pat>> {
        crate::stack::deep(|| {
            if (v.len() != rows.width) || (tys.len() != rows.width) {
                self.broke("a list of patterns is not as wide as its matrix");
                return None;
            }
            let (Some((head, tail)), Some((&ty, tail_tys))) = (v.split_first(), tys.split_first()) else {
                return rows.rows.is_empty().then(Vec::new);
            };
            let mut expanded = Matrix::new(rows.width);
            for row in &rows.rows {
                for alternative in expand_or(row) {
                    self.push(&mut expanded, alternative);
                }
            }
            let rows = expanded;
            match head {
                Pat::Or(alternatives) => alternatives.iter().find_map(|alternative| {
                    let v: Vec<Pat> = std::iter::once(alternative.clone())
                        .chain(tail.iter().cloned())
                        .collect();
                    self.useful(&rows, &v, tys)
                }),
                Pat::Ctor(ctor, args) => self.useful_ctor(&rows, ctor, args.clone(), tail, ty, tail_tys),
                Pat::Wild => {
                    let used: Vec<Ctor> = rows
                        .heads()
                        .filter_map(|(head, _)| match head {
                            Pat::Ctor(ctor, _) => Some(ctor.clone()),
                            _ => None,
                        })
                        .collect();
                    let all = match self.domain(ty) {
                        Some(domain) => Some(Self::segments(&domain, &rows)),
                        None => self.ctors(ty),
                    };
                    let is_used = |ctor: &Ctor| used.iter().any(|u| u.covers(ctor));
                    if let Some(all) = &all
                        && all.iter().all(is_used)
                    {
                        return all.iter().find_map(|ctor| {
                            let wilds = vec![Pat::Wild; self.parts(ty, ctor)?.len()];
                            self.useful_ctor(&rows, ctor, wilds, tail, ty, tail_tys)
                        });
                    }
                    let mut rest = Matrix::new(rows.width - 1);
                    for (head, others) in rows.heads() {
                        if matches!(head, Pat::Wild) {
                            self.push(&mut rest, others.to_vec());
                        }
                    }
                    let witness = self.useful(&rest, tail, tail_tys)?;
                    let missing = match all.and_then(|all| all.into_iter().find(|ctor| !is_used(ctor))) {
                        Some(ctor) => {
                            let wilds = vec![Pat::Wild; self.parts(ty, &ctor)?.len()];
                            Pat::Ctor(ctor, wilds)
                        }
                        None => Pat::Wild,
                    };
                    Some(std::iter::once(missing).chain(witness).collect())
                }
            }
        })
    }

    /// `useful` for a first column of type `ty` built by `ctor` with parts
    /// `args`, the other columns being `tail`, of types `tail_tys`.
    fn useful_ctor(
        &mut self,
        rows: &Matrix,
        ctor: &Ctor,
        args: Vec<Pat>,
        tail: &[Pat],
        ty: TyId,
        tail_tys: &[TyId],
    ) -> Option<Vec<Pat>> {
        let parts = self.parts(ty, ctor)?;
        let n = parts.len();
        let mut specialized = Matrix::new(n + tail.len());
        for (head, others) in rows.heads() {
            let row: Vec<Pat> = match head {
                Pat::Ctor(c, sub) if c.covers(ctor) => sub.iter().cloned().chain(others.iter().cloned()).collect(),
                Pat::Ctor(..) => continue,
                _ => std::iter::repeat_n(Pat::Wild, n)
                    .chain(others.iter().cloned())
                    .collect(),
            };
            self.push(&mut specialized, row);
        }
        let v: Vec<Pat> = args.into_iter().chain(tail.iter().cloned()).collect();
        let tys: Vec<TyId> = parts.into_iter().chain(tail_tys.iter().copied()).collect();
        let witness = self.useful(&specialized, &v, &tys)?;
        // As wide as `specialized`, which is `n` wider than `tail`.
        if witness.len() < n {
            self.broke("an example of a missed value is narrower than its constructor");
            return None;
        }
        let (inner, rest) = witness.split_at(n);
        Some(
            std::iter::once(Pat::Ctor(ctor.clone(), inner.to_vec()))
                .chain(rest.iter().cloned())
                .collect(),
        )
    }

    // ---------------------------------------------------------------------
    // Examples

    /// An example value as source text.
    fn show(&mut self, pat: &Pat, ty: TyId) -> String {
        crate::stack::deep(|| {
            let Pat::Ctor(ctor, args) = pat else { return "_".to_string() };
            match ctor {
                Ctor::Bool(value) => value.to_string(),
                Ctor::Null => "null".to_string(),
                Ctor::Present => match (self.parts(ty, ctor).as_deref(), args.first()) {
                    (Some(&[inner]), Some(arg)) => format!("{}!", self.show(arg, inner)),
                    _ => self.unshown("a `v!` example has no value inside"),
                },
                Ctor::Variant(index) => match self.variants(ty).get(*index as usize) {
                    Some(name) => format!(".{name}"),
                    None => self.unshown("an example names a variant its type does not have"),
                },
                Ctor::Lit => "_".to_string(),
                Ctor::Range(lo, hi) => {
                    let value = nearest_zero(*lo, *hi);
                    match self.db.types.kind(ty) {
                        // The domain of `char` leaves out what is not a
                        // scalar value.
                        TyKind::Prim(Prim::Char) => match u32::try_from(value).ok().and_then(char::from_u32) {
                            Some(c) => format!("{c:?}"),
                            None => self.unshown("a `char` example is not a scalar value"),
                        },
                        _ => value.to_string(),
                    }
                }
                Ctor::Single => match (self.db.types.kind(ty), args.first()) {
                    (TyKind::Ref { to, .. }, Some(arg)) => self.show(arg, to),
                    (TyKind::Ref { .. }, None) => self.unshown("a reference example has no value behind it"),
                    _ => self.show_struct(args, ty),
                },
                Ctor::Field(index) => {
                    let field = self
                        .fields(ty)
                        .and_then(|(fields, _)| fields.get(*index as usize).copied());
                    let (Some((field, field_ty)), Some(arg)) = (field, args.first()) else {
                        return self.unshown("an example names a field its type does not have");
                    };
                    let name = match field {
                        Field::Named(name) => self.db.name(name).to_string(),
                        Field::Index(i) => i.to_string(),
                    };
                    match self.db.types.kind(field_ty) {
                        TyKind::Prim(Prim::Void) => format!(".{{ {name} }}"),
                        _ => format!(".{{ {name}: {} }}", self.show(arg, field_ty)),
                    }
                }
            }
        })
    }

    /// The text for an example that could not be written: recorded as an
    /// inconsistency.
    fn unshown(&mut self, what: &'static str) -> String {
        self.broke(what);
        "_".to_string()
    }

    /// A struct example: the fields that matter, and `..` for the rest.
    fn show_struct(&mut self, args: &[Pat], ty: TyId) -> String {
        let Some((fields, _)) = self.fields(ty) else {
            return self.unshown("a struct example is of a type that is not a struct");
        };
        if args.iter().all(|a| matches!(a, Pat::Wild)) {
            return "_".to_string();
        }
        let mut parts = Vec::new();
        for ((field, field_ty), arg) in fields.iter().zip(args) {
            match field {
                Field::Index(_) => parts.push(self.show(arg, *field_ty)),
                Field::Named(name) if !matches!(arg, Pat::Wild) => {
                    let name = self.db.name(*name).to_string();
                    parts.push(format!("{name}: {}", self.show(arg, *field_ty)));
                }
                Field::Named(_) => {}
            }
        }
        if parts.len() < fields.len() {
            parts.push("..".to_string());
        }
        format!(".{{ {} }}", parts.join(", "))
    }
}

/// The value of `lo..=hi` nearest to zero.
fn nearest_zero(lo: i128, hi: i128) -> i128 {
    0.clamp(lo, hi)
}

/// A row whose first pattern is an or-pattern, as one row per alternative,
/// each as wide as `row`.
fn expand_or(row: &[Pat]) -> Vec<Vec<Pat>> {
    crate::stack::deep(|| match row.split_first() {
        Some((Pat::Or(alternatives), others)) => alternatives
            .iter()
            .flat_map(|alternative| {
                let row: Vec<Pat> = std::iter::once(alternative.clone())
                    .chain(others.iter().cloned())
                    .collect();
                expand_or(&row)
            })
            .collect(),
        _ => vec![row.to_vec()],
    })
}
