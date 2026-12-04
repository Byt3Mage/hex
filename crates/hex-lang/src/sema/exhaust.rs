//! Exhaustiveness: whether a list of patterns matches every value of a
//! type, and if not, an example of a value it misses, for the message.
//!
//! The method is the usual one for ML-style patterns. Each pattern is
//! reduced to constructors with sub-patterns: `true`, `null`, `x!`, an enum
//! variant, a union variant, or a struct as one constructor holding its
//! fields. A type with a known, finite set of constructors (`bool`,
//! optionals, enums and unions) is covered when every constructor is,
//! recursively; numbers, characters and strings have too many values, so
//! only a pattern that matches anything covers them.
//!
//! The question asked is "is the wildcard useful after these rows?": if
//! some value gets past every row, the wildcard would match it, and that
//! value is the example.

use crate::{
    db::Db,
    resolve::{DefResolution, PatRes},
    sema::{
        items::AdtKind,
        subst::Subst,
        thir::{Tables, Value},
        ty::{Field, GenericId, Prim, TyId, TyKind},
    },
    syntax::ast::*,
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
    /// A literal, range or constant of a type with too many values to
    /// list. Such a pattern never covers its type, so which value it is
    /// does not matter here.
    Lit,
}

/// A pattern reduced to constructors.
#[derive(Clone, Debug)]
enum Pat {
    Wild,
    Ctor(Ctor, Vec<Pat>),
    Or(Vec<Pat>),
}

/// An example of a value that `pats` all miss, written as a pattern, or
/// `None` when every value of `ty` matches one of them. `ty` must be fully
/// resolved.
pub fn missing(db: &mut Db, ast: &Ast, res: &DefResolution, body: &Tables, pats: &[PatId], ty: TyId) -> Option<String> {
    if db.types.contains_error(ty) {
        return None;
    }
    let mut cx = Cx { db, ast, res, body };
    let rows: Vec<Vec<Pat>> = pats.iter().map(|&pat| vec![cx.lower(pat, ty)]).collect();
    let witness = cx.useful(&rows, &[Pat::Wild], &[ty])?;
    Some(cx.show(&witness[0], ty))
}

struct Cx<'a> {
    db: &'a mut Db,
    ast: &'a Ast,
    res: &'a DefResolution,
    body: &'a Tables,
}

impl Cx<'_> {
    // ---------------------------------------------------------------------
    // Reducing patterns

    fn lower(&mut self, pat: PatId, ty: TyId) -> Pat {
        let kind = &self.ast[pat].kind;
        match kind {
            PatKind::Wild | PatKind::Error => return Pat::Wild,
            PatKind::Bind { .. } => {
                return match self.res.pats.get(&pat) {
                    Some(PatRes::Const(_)) => Pat::Ctor(Ctor::Lit, Vec::new()),
                    _ => Pat::Wild,
                };
            }
            PatKind::Or(alternatives) => {
                let alternatives = alternatives.clone();
                return Pat::Or(alternatives.iter().map(|&a| self.lower(a, ty)).collect());
            }
            _ => {}
        }
        // Every other pattern looks through references.
        if let TyKind::Ref { to, .. } = *self.db.types.kind(ty) {
            return Pat::Ctor(Ctor::Single, vec![self.lower(pat, to)]);
        }
        match kind.clone() {
            PatKind::Lit(expr) => Pat::Ctor(self.literal(expr), Vec::new()),
            PatKind::Path(expr) => match self.body.values.get(&expr) {
                Some(Value::Variant { index, .. }) => Pat::Ctor(Ctor::Variant(*index), Vec::new()),
                _ => Pat::Ctor(Ctor::Lit, Vec::new()),
            },
            PatKind::Range { .. } => Pat::Ctor(Ctor::Lit, Vec::new()),
            PatKind::EnumVariant(name) => match self.variants(ty).iter().position(|v| *v == self.db.name(name.name)) {
                Some(index) => Pat::Ctor(Ctor::Variant(index as u32), Vec::new()),
                None => Pat::Wild,
            },
            PatKind::Present(inner) => match *self.db.types.kind(ty) {
                TyKind::Optional(inner_ty) => Pat::Ctor(Ctor::Present, vec![self.lower(inner, inner_ty)]),
                _ => Pat::Wild,
            },
            PatKind::Struct { fields, .. } => self.lower_struct(&fields, ty),
            PatKind::Wild | PatKind::Error | PatKind::Bind { .. } | PatKind::Or(_) => unreachable!("handled above"),
        }
    }

    fn lower_struct(&mut self, fields: &[FieldPat], ty: TyId) -> Pat {
        let Some((layout, union)) = self.fields(ty) else { return Pat::Wild };
        let positional = layout.iter().any(|(f, _)| matches!(f, Field::Index(_)));
        let mut subs = vec![Pat::Wild; layout.len()];
        let mut next = 0;
        let mut given = None;
        for field in fields {
            let (index, sub) = match *field {
                FieldPat::Named { name, pat } => (layout.iter().position(|(f, _)| *f == Field::Named(name.name)), pat),
                FieldPat::Positional(pat) if positional => {
                    next += 1;
                    (Some(next - 1).filter(|&i| i < layout.len()), pat)
                }
                FieldPat::Positional(pat) => match self.ast[pat].kind {
                    PatKind::Bind { name, .. } => (layout.iter().position(|(f, _)| *f == Field::Named(name.name)), pat),
                    _ => (None, pat),
                },
            };
            if let Some(index) = index {
                subs[index] = self.lower(sub, layout[index].1);
                given = Some(index);
            }
        }
        match (union, given) {
            (true, Some(index)) => Pat::Ctor(Ctor::Field(index as u32), vec![subs.swap_remove(index)]),
            (true, None) => Pat::Wild,
            (false, _) => Pat::Ctor(Ctor::Single, subs),
        }
    }

    fn literal(&self, expr: ExprId) -> Ctor {
        match self.ast[expr].kind {
            ExprKind::Lit(Lit::Bool(value)) => Ctor::Bool(value),
            ExprKind::Lit(Lit::Null) => Ctor::Null,
            _ => Ctor::Lit,
        }
    }

    // ---------------------------------------------------------------------
    // Types

    /// Every constructor of `ty`, or `None` when it has too many to list.
    fn ctors(&mut self, ty: TyId) -> Option<Vec<Ctor>> {
        Some(match self.db.types.kind(ty).clone() {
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

    /// The types of the parts a constructor of `ty` holds.
    fn arity(&mut self, ty: TyId, ctor: &Ctor) -> Vec<TyId> {
        match (ctor, self.db.types.kind(ty).clone()) {
            (Ctor::Present, TyKind::Optional(inner)) => vec![inner],
            (Ctor::Single, TyKind::Ref { to, .. }) => vec![to],
            (Ctor::Single, _) => self
                .fields(ty)
                .map(|(f, _)| f.iter().map(|&(_, t)| t).collect())
                .unwrap_or_default(),
            (Ctor::Field(index), _) => match self.fields(ty) {
                Some((fields, _)) => vec![fields[*index as usize].1],
                None => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    /// The fields of a struct or union type, with its arguments filled in,
    /// and whether it is a union.
    fn fields(&mut self, ty: TyId) -> Option<(Vec<(Field, TyId)>, bool)> {
        match self.db.types.kind(ty).clone() {
            TyKind::Named { def, args } => {
                let (fields, union) = match self.db.adt(def).kind.clone() {
                    AdtKind::Struct(fields) => (fields, false),
                    AdtKind::Union(fields) => (fields, true),
                    AdtKind::Enum { .. } => return None,
                };
                let mut subst = Subst::new();
                for (index, arg) in args.iter().enumerate() {
                    subst.insert(GenericId { owner: def, index: index as u32 }, arg.clone());
                }
                Some((fields.iter().map(|&(f, t)| (f, subst.ty(self.db, t))).collect(), union))
            }
            TyKind::Record { union, fields } => Some((fields.to_vec(), union)),
            _ => None,
        }
    }

    fn is_enum(&mut self, ty: TyId) -> bool {
        match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => matches!(self.db.adt(*def).kind, AdtKind::Enum { .. }),
            TyKind::Enum { .. } => true,
            _ => false,
        }
    }

    /// The names of the variants of an enum type, in order.
    fn variants(&mut self, ty: TyId) -> Vec<String> {
        let variants = match self.db.types.kind(ty).clone() {
            TyKind::Named { def, .. } => match self.db.adt(def).kind.clone() {
                AdtKind::Enum { variants, .. } => variants,
                _ => Vec::new(),
            },
            TyKind::Enum { variants, .. } => variants.to_vec(),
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
    /// by some row.
    fn useful(&mut self, rows: &[Vec<Pat>], v: &[Pat], tys: &[TyId]) -> Option<Vec<Pat>> {
        let Some((head, tail)) = v.split_first() else {
            return rows.is_empty().then(Vec::new);
        };
        let rows: Vec<Vec<Pat>> = rows.iter().flat_map(|row| expand_or(row)).collect();
        match head {
            Pat::Or(alternatives) => alternatives.iter().find_map(|alternative| {
                let v: Vec<Pat> = std::iter::once(alternative.clone())
                    .chain(tail.iter().cloned())
                    .collect();
                self.useful(&rows, &v, tys)
            }),
            Pat::Ctor(ctor, args) => self.useful_ctor(&rows, ctor, args.clone(), tail, tys),
            Pat::Wild => {
                let used: Vec<Ctor> = rows
                    .iter()
                    .filter_map(|row| match &row[0] {
                        Pat::Ctor(ctor, _) => Some(ctor.clone()),
                        _ => None,
                    })
                    .collect();
                let all = self.ctors(tys[0]);
                if let Some(all) = &all
                    && all.iter().all(|ctor| used.contains(ctor))
                {
                    return all.iter().find_map(|ctor| {
                        let wilds = vec![Pat::Wild; self.arity(tys[0], ctor).len()];
                        self.useful_ctor(&rows, ctor, wilds, tail, tys)
                    });
                }
                let rest: Vec<Vec<Pat>> = rows
                    .iter()
                    .filter(|row| matches!(row[0], Pat::Wild))
                    .map(|row| row[1..].to_vec())
                    .collect();
                let witness = self.useful(&rest, tail, &tys[1..])?;
                let missing = match all.and_then(|all| all.into_iter().find(|ctor| !used.contains(ctor))) {
                    Some(ctor) => {
                        let wilds = vec![Pat::Wild; self.arity(tys[0], &ctor).len()];
                        Pat::Ctor(ctor, wilds)
                    }
                    None => Pat::Wild,
                };
                Some(std::iter::once(missing).chain(witness).collect())
            }
        }
    }

    /// `useful` for a first column built by `ctor` with parts `args`.
    fn useful_ctor(
        &mut self,
        rows: &[Vec<Pat>],
        ctor: &Ctor,
        args: Vec<Pat>,
        tail: &[Pat],
        tys: &[TyId],
    ) -> Option<Vec<Pat>> {
        let parts = self.arity(tys[0], ctor);
        let n = parts.len();
        let specialized: Vec<Vec<Pat>> = rows
            .iter()
            .filter_map(|row| match &row[0] {
                Pat::Ctor(c, sub) if c == ctor => Some(sub.iter().cloned().chain(row[1..].iter().cloned()).collect()),
                Pat::Ctor(..) => None,
                _ => Some(
                    std::iter::repeat_n(Pat::Wild, n)
                        .chain(row[1..].iter().cloned())
                        .collect(),
                ),
            })
            .collect();
        let v: Vec<Pat> = args.into_iter().chain(tail.iter().cloned()).collect();
        let tys: Vec<TyId> = parts.into_iter().chain(tys[1..].iter().copied()).collect();
        let witness = self.useful(&specialized, &v, &tys)?;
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
        let Pat::Ctor(ctor, args) = pat else { return "_".to_string() };
        match ctor {
            Ctor::Bool(value) => value.to_string(),
            Ctor::Null => "null".to_string(),
            Ctor::Present => {
                let inner = self.arity(ty, ctor)[0];
                format!("{}!", self.show(&args[0], inner))
            }
            Ctor::Variant(index) => format!(".{}", self.variants(ty)[*index as usize]),
            Ctor::Lit => "_".to_string(),
            Ctor::Single => match *self.db.types.kind(ty) {
                TyKind::Ref { to, .. } => self.show(&args[0], to),
                _ => self.show_struct(args, ty),
            },
            Ctor::Field(index) => {
                let (fields, _) = self.fields(ty).expect("a union has fields");
                let (field, field_ty) = fields[*index as usize];
                let name = match field {
                    Field::Named(name) => self.db.name(name).to_string(),
                    Field::Index(i) => i.to_string(),
                };
                match *self.db.types.kind(field_ty) {
                    TyKind::Prim(Prim::Void) => format!(".{{ {name} }}"),
                    _ => format!(".{{ {name}: {} }}", self.show(&args[0], field_ty)),
                }
            }
        }
    }

    /// A struct example: the fields that matter, and `..` for the rest.
    fn show_struct(&mut self, args: &[Pat], ty: TyId) -> String {
        let Some((fields, _)) = self.fields(ty) else { return "_".to_string() };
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

/// A row whose first pattern is an or-pattern, as one row per alternative.
fn expand_or(row: &[Pat]) -> Vec<Vec<Pat>> {
    match &row[0] {
        Pat::Or(alternatives) => alternatives
            .iter()
            .flat_map(|alternative| {
                let row: Vec<Pat> = std::iter::once(alternative.clone())
                    .chain(row[1..].iter().cloned())
                    .collect();
                expand_or(&row)
            })
            .collect(),
        _ => vec![row.to_vec()],
    }
}
