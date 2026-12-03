//! Exhaustiveness of `match` and irrefutability of `let`, parameter and
//! `for` patterns, by the usefulness algorithm with constructor splitting
//! for integer and `char` ranges.

use super::{
    Const, Level, SemaErrorKind, Ty, TyKind,
    check::{Checker, ExhaustCheck},
    solve::int_domain,
    thir::*,
};
use crate::resolve::{DefId, DefKind};

#[derive(Clone, Debug, PartialEq)]
enum Ctor {
    Bool(bool),
    Null,
    Present,
    /// An enum value.
    Variant(i128),
    /// The one constructor of a struct, tuple, reference or `void`.
    Single,
    /// A union variant, by field index.
    Field(u32),
    /// An inclusive range of an integer type or `char`.
    Range(i128, i128),
    /// A float or string literal, which never covers its whole type.
    Opaque(TLit),
    /// A constant whose value is not a simple literal.
    ConstItem(DefId),
}

#[derive(Clone, Debug)]
enum Pat {
    Wild,
    Ctor(Ctor, Vec<Pat>),
    Or(Vec<Pat>),
}

pub(crate) fn check(checker: &mut Checker<'_>, check: ExhaustCheck) {
    let scrutinee = checker.infer.resolve(checker.lower.db, check.scrutinee);
    let scrutinee = checker.normalize_deep(scrutinee);
    if matches!(checker.db().ty(scrutinee), TyKind::Error) {
        return;
    }
    let rows: Vec<Vec<Pat>> = check
        .arms
        .iter()
        .filter(|(_, guarded)| !guarded)
        .map(|&(pat, _)| vec![lower(checker, pat)])
        .collect();
    if check.arms.iter().any(|&(pat, _)| has_error(checker, pat)) {
        return;
    }
    let Some(witness) = missing(checker, rows, vec![scrutinee]) else {
        return;
    };
    let shown = render(checker, &witness[0], scrutinee);
    let kind = if check.irrefutable {
        SemaErrorKind::RefutablePattern { missing: shown }
    } else {
        SemaErrorKind::NonExhaustive { missing: shown }
    };
    checker.error(check.span, kind);
}

fn has_error(checker: &Checker<'_>, pat: TPatId) -> bool {
    match &checker.thir.pat(pat).kind {
        TPatKind::Error => true,
        TPatKind::Struct { fields } => fields.iter().any(|&(_, p)| has_error(checker, p)),
        TPatKind::Union { pat, .. } | TPatKind::Present(pat) | TPatKind::Deref { inner: pat, .. } => {
            has_error(checker, *pat)
        }
        TPatKind::Or(alts) => alts.iter().any(|&p| has_error(checker, p)),
        _ => false,
    }
}

fn lower(checker: &mut Checker<'_>, pat: TPatId) -> Pat {
    let node = checker.thir.pat(pat).clone();
    match node.kind {
        TPatKind::Wild | TPatKind::Bind { .. } | TPatKind::Error => Pat::Wild,
        TPatKind::Lit(lit) => match lit {
            TLit::Bool(b) => Pat::Ctor(Ctor::Bool(b), Vec::new()),
            TLit::Null => Pat::Ctor(Ctor::Null, Vec::new()),
            TLit::Int(v) => Pat::Ctor(Ctor::Range(v, v), Vec::new()),
            TLit::Char(c) => {
                let v = i128::from(u32::from(c));
                Pat::Ctor(Ctor::Range(v, v), Vec::new())
            }
            TLit::Void => Pat::Ctor(Ctor::Single, Vec::new()),
            other => Pat::Ctor(Ctor::Opaque(other), Vec::new()),
        },
        TPatKind::Range { lo, hi } => Pat::Ctor(Ctor::Range(lo, hi), Vec::new()),
        TPatKind::Const(def) => {
            let level = checker.db().const_level(def).ok().map(|l| l.level.clone());
            match level {
                Some(Level::Const(Const::Int(poly), _)) if poly.as_constant().is_some() => {
                    let v = poly.as_constant().expect("checked");
                    Pat::Ctor(Ctor::Range(v, v), Vec::new())
                }
                Some(Level::Const(Const::Bool(b), _)) => Pat::Ctor(Ctor::Bool(b), Vec::new()),
                Some(Level::Const(Const::Char(c), _)) => {
                    let v = i128::from(u32::from(c));
                    Pat::Ctor(Ctor::Range(v, v), Vec::new())
                }
                Some(Level::Const(Const::Enum { def: enum_def, variant }, _)) => {
                    let value = checker
                        .db()
                        .adt(enum_def)
                        .variants
                        .get(variant as usize)
                        .map_or(0, |v| v.value);
                    Pat::Ctor(Ctor::Variant(value), Vec::new())
                }
                _ => Pat::Ctor(Ctor::ConstItem(def), Vec::new()),
            }
        }
        TPatKind::EnumValue(v) => Pat::Ctor(Ctor::Variant(v), Vec::new()),
        TPatKind::Struct { fields } => {
            let count = checker.fields_of(node.ty).map_or(0, |(f, _, _)| f.len());
            let mut args = vec![Pat::Wild; count];
            for (index, sub) in fields {
                if (index as usize) < count {
                    args[index as usize] = lower(checker, sub);
                }
            }
            Pat::Ctor(Ctor::Single, args)
        }
        TPatKind::Union { index, pat } => Pat::Ctor(Ctor::Field(index), vec![lower(checker, pat)]),
        TPatKind::Or(alts) => Pat::Or(alts.into_iter().map(|a| lower(checker, a)).collect()),
        TPatKind::Present(inner) => Pat::Ctor(Ctor::Present, vec![lower(checker, inner)]),
        TPatKind::Deref { inner, .. } => Pat::Ctor(Ctor::Single, vec![lower(checker, inner)]),
    }
}

/// Every constructor of `ty`, or `None` when it has too many to list.
fn all_ctors(checker: &mut Checker<'_>, ty: Ty) -> Option<Vec<Ctor>> {
    let kind = checker.db().ty(ty).clone();
    if let Some((lo, hi)) = int_domain(&kind) {
        if matches!(kind, TyKind::Char) {
            return Some(vec![Ctor::Range(0, 0xD7FF), Ctor::Range(0xE000, 0x10FFFF)]);
        }
        return Some(vec![Ctor::Range(lo, hi)]);
    }
    match kind {
        TyKind::Bool => Some(vec![Ctor::Bool(false), Ctor::Bool(true)]),
        TyKind::Optional(_) => Some(vec![Ctor::Null, Ctor::Present]),
        TyKind::Never => Some(Vec::new()),
        TyKind::Void | TyKind::Ref(_) | TyKind::RefMut(_) | TyKind::RefStatic(_) | TyKind::Struct(_) => {
            Some(vec![Ctor::Single])
        }
        TyKind::Enum { variants, .. } => Some(variants.iter().map(|(_, v)| Ctor::Variant(*v)).collect()),
        TyKind::Union(fields) => Some((0..fields.len() as u32).map(Ctor::Field).collect()),
        TyKind::Adt { def, .. } => {
            let adt = checker.db().adt(def);
            match checker.db().def(def).kind {
                DefKind::Enum => Some(adt.variants.iter().map(|v| Ctor::Variant(v.value)).collect()),
                DefKind::Union => Some((0..adt.fields.len() as u32).map(Ctor::Field).collect()),
                _ => Some(vec![Ctor::Single]),
            }
        }
        _ => None,
    }
}

/// The types of the values inside constructor `ctor` of `ty`.
fn ctor_fields(checker: &mut Checker<'_>, ty: Ty, ctor: &Ctor) -> Vec<Ty> {
    match (checker.db().ty(ty).clone(), ctor) {
        (TyKind::Optional(inner), Ctor::Present) => vec![inner],
        (TyKind::Ref(inner) | TyKind::RefMut(inner) | TyKind::RefStatic(inner), Ctor::Single) => vec![inner],
        (_, Ctor::Single) => checker
            .fields_of(ty)
            .map(|(f, _, _)| f.iter().map(|f| f.1).collect())
            .unwrap_or_default(),
        (_, Ctor::Field(index)) => checker
            .fields_of(ty)
            .and_then(|(f, _, _)| f.get(*index as usize).map(|f| f.1))
            .into_iter()
            .collect(),
        _ => Vec::new(),
    }
}

/// Whether a pattern constructor `head` matches every value of `ctor`.
fn covers(head: &Ctor, ctor: &Ctor) -> bool {
    match (head, ctor) {
        (Ctor::Range(a, b), Ctor::Range(c, d)) => (a <= c) && (d <= b),
        _ => head == ctor,
    }
}

/// Splits the listed constructors so that every range in `heads` either
/// covers a piece or misses it entirely.
fn split(all: Vec<Ctor>, heads: &[Ctor]) -> Vec<Ctor> {
    let mut bounds: Vec<i128> = Vec::new();
    for head in heads {
        if let Ctor::Range(lo, hi) = head {
            bounds.push(*lo);
            bounds.push(hi + 1);
        }
    }
    bounds.sort_unstable();
    bounds.dedup();
    let mut out = Vec::new();
    for ctor in all {
        let Ctor::Range(lo, hi) = ctor else {
            out.push(ctor);
            continue;
        };
        let mut start = lo;
        for &bound in &bounds {
            if bound > start && bound <= hi {
                out.push(Ctor::Range(start, bound - 1));
                start = bound;
            }
        }
        out.push(Ctor::Range(start, hi));
    }
    out
}

fn expand(rows: Vec<Vec<Pat>>) -> Vec<Vec<Pat>> {
    let mut out = Vec::new();
    for row in rows {
        match row.first() {
            Some(Pat::Or(alts)) => {
                let expanded: Vec<Vec<Pat>> = alts
                    .iter()
                    .map(|alt| std::iter::once(alt.clone()).chain(row[1..].iter().cloned()).collect())
                    .collect();
                out.extend(expand(expanded));
            }
            _ => out.push(row),
        }
    }
    out
}

/// A list of values, one per type in `tys`, that no row matches, if any.
fn missing(checker: &mut Checker<'_>, rows: Vec<Vec<Pat>>, tys: Vec<Ty>) -> Option<Vec<Pat>> {
    if tys.is_empty() {
        return rows.is_empty().then(Vec::new);
    }
    let rows = expand(rows);
    let ty = tys[0];
    let heads: Vec<Ctor> = rows
        .iter()
        .filter_map(|row| match &row[0] {
            Pat::Ctor(c, _) => Some(c.clone()),
            _ => None,
        })
        .collect();
    let default = |rows: &[Vec<Pat>]| -> Vec<Vec<Pat>> {
        rows.iter()
            .filter(|row| matches!(row[0], Pat::Wild))
            .map(|row| row[1..].to_vec())
            .collect()
    };
    match all_ctors(checker, ty) {
        Some(all) => {
            let pieces = split(all, &heads);
            let uncovered: Vec<Ctor> = pieces
                .iter()
                .filter(|c| !heads.iter().any(|h| covers(h, c)))
                .cloned()
                .collect();
            if uncovered.is_empty() {
                for ctor in pieces {
                    let field_tys = ctor_fields(checker, ty, &ctor);
                    let arity = field_tys.len();
                    let specialized: Vec<Vec<Pat>> = rows
                        .iter()
                        .filter_map(|row| match &row[0] {
                            Pat::Wild => Some(
                                std::iter::repeat_n(Pat::Wild, arity)
                                    .chain(row[1..].iter().cloned())
                                    .collect(),
                            ),
                            Pat::Ctor(head, args) if covers(head, &ctor) => {
                                let mut args = args.clone();
                                args.resize(arity, Pat::Wild);
                                Some(args.into_iter().chain(row[1..].iter().cloned()).collect())
                            }
                            _ => None,
                        })
                        .collect();
                    let next_tys: Vec<Ty> = field_tys.into_iter().chain(tys[1..].iter().copied()).collect();
                    if let Some(witness) = missing(checker, specialized, next_tys) {
                        let (inner, rest) = witness.split_at(arity);
                        let mut out = vec![Pat::Ctor(ctor, inner.to_vec())];
                        out.extend_from_slice(rest);
                        return Some(out);
                    }
                }
                None
            } else {
                let rest = missing(checker, default(&rows), tys[1..].to_vec())?;
                let ctor = uncovered[0].clone();
                let arity = ctor_fields(checker, ty, &ctor).len();
                let mut out = vec![Pat::Ctor(ctor, vec![Pat::Wild; arity])];
                out.extend(rest);
                Some(out)
            }
        }
        None => {
            let rest = missing(checker, default(&rows), tys[1..].to_vec())?;
            let mut out = vec![Pat::Wild];
            out.extend(rest);
            Some(out)
        }
    }
}

/// Writes a witness as a pattern the user could add.
fn render(checker: &mut Checker<'_>, pat: &Pat, ty: Ty) -> String {
    let (ctor, args) = match pat {
        Pat::Wild | Pat::Or(_) => return "_".to_string(),
        Pat::Ctor(ctor, args) => (ctor, args),
    };
    let kind = checker.db().ty(ty).clone();
    match ctor {
        Ctor::Bool(b) => b.to_string(),
        Ctor::Null => "null".to_string(),
        Ctor::Present => {
            let inner = match kind {
                TyKind::Optional(inner) => inner,
                _ => ty,
            };
            format!("{}!", render_inner(checker, args.first(), inner))
        }
        Ctor::Variant(value) => {
            let name = match kind {
                TyKind::Enum { variants, .. } => variants.iter().find(|(_, v)| v == value).map(|(n, _)| *n),
                TyKind::Adt { def, .. } => checker
                    .db()
                    .adt(def)
                    .variants
                    .iter()
                    .find(|v| v.value == *value)
                    .map(|v| v.name),
                _ => None,
            };
            match name {
                Some(name) => format!(".{}", checker.db().name(name)),
                None => value.to_string(),
            }
        }
        Ctor::Range(lo, _) => match kind {
            TyKind::Char => char::from_u32(*lo as u32).map_or(lo.to_string(), |c| format!("{c:?}")),
            _ => lo.to_string(),
        },
        Ctor::Single => match kind {
            TyKind::Ref(inner) | TyKind::RefMut(inner) | TyKind::RefStatic(inner) => {
                render_inner(checker, args.first(), inner)
            }
            TyKind::Void => "{}".to_string(),
            _ => {
                let fields = checker.fields_of(ty).map(|(f, _, _)| f).unwrap_or_default();
                let parts: Vec<String> = fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        let value = render_inner(checker, args.get(i), f.1);
                        match f.0 {
                            Some(name) => format!("{}: {value}", checker.lower.db.name(name)),
                            None => value,
                        }
                    })
                    .collect();
                let head = match kind {
                    TyKind::Adt { def, .. } => checker.db().def_name(def),
                    _ => ".".to_string(),
                };
                if head == "." {
                    format!(".{{ {} }}", parts.join(", "))
                } else {
                    format!("{head} {{ {} }}", parts.join(", "))
                }
            }
        },
        Ctor::Field(index) => {
            let fields = checker.fields_of(ty).map(|(f, _, _)| f).unwrap_or_default();
            let Some(field) = fields.get(*index as usize).cloned() else {
                return "_".to_string();
            };
            let name = field
                .0
                .map_or(index.to_string(), |n| checker.lower.db.name(n).to_string());
            let body = if matches!(checker.db().ty(field.1), TyKind::Void) {
                name
            } else {
                format!("{name}: {}", render_inner(checker, args.first(), field.1))
            };
            match kind {
                TyKind::Adt { def, .. } => format!("{} {{ {body} }}", checker.db().def_name(def)),
                _ => format!(".{{ {body} }}"),
            }
        }
        Ctor::Opaque(_) | Ctor::ConstItem(_) => "_".to_string(),
    }
}

fn render_inner(checker: &mut Checker<'_>, pat: Option<&Pat>, ty: Ty) -> String {
    match pat {
        Some(pat) => render(checker, pat, ty),
        None => "_".to_string(),
    }
}
