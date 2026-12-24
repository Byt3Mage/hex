//! The rules one declaration must follow, checked once what it says is known.
//! What it is written with is checked here too: an argument against the bound
//! of its parameter, which can need every impl of the program.

use hex_syntax::{fx::HashSet, list::List, span::Span};

use super::{
    TypeErrorKind, impls,
    items::{ConstKind, Fields, Notes, ParamKind, Written},
    kinds,
    layout::NoLayout,
    subst::{Subst, mentions},
    traits::{self, Answer, Env},
    ty::{Arg, Fold, GenericId, Origin, TyId, TyKind, Types, fold_kind},
    values,
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind},
};

/// Every type error in the declaration `def`, its body apart.
pub(crate) fn check(db: &mut Db, def: DefId) -> Vec<Diagnostic> {
    let kind = db.def(def).kind;
    let mut check = Check {
        file: db.def(def).file,
        def,
        out: Vec::new(),
        sized: HashSet::default(),
        db,
    };
    match kind {
        DefKind::Module => return check.out,
        DefKind::Derive => return impls::check_derive_block(check.db, def),
        _ => {}
    }
    let generics = check.db.generics(def);
    check.notes(&generics.notes);
    match kind {
        DefKind::Fn => {
            let signature = check.db.signature(def);
            check.notes(&signature.notes);
        }
        DefKind::Struct | DefKind::Union => {
            let fields = check.db.fields(def);
            check.notes(&fields.notes);
            check.fields(kind, &fields);
        }
        DefKind::Trait => {
            let item = check.db.trait_item(def);
            check.notes(&item.notes);
        }
        DefKind::Impl => {
            let header = check.db.impl_header(def);
            check.notes(&header.notes);
            let errors = impls::check(check.db, def);
            check.out.extend(errors);
        }
        DefKind::Const | DefKind::Static => {
            let item = check.db.const_item(def);
            check.notes(&item.notes);
            check.constant(kind, item.kind);
        }
        DefKind::Module | DefKind::Derive => {}
    }
    check.out
}

/// The errors that lowering part of the body of `def` found, and those in how
/// the types there are written.
pub(crate) fn written(db: &mut Db, def: DefId, notes: &Notes) -> Vec<Diagnostic> {
    if notes.diagnostics.is_empty() && notes.written.is_empty() {
        return Vec::new();
    }
    let mut check = Check {
        file: db.def(def).file,
        def,
        out: Vec::new(),
        sized: HashSet::default(),
        db,
    };
    check.notes(notes);
    check.out
}

struct Check<'a> {
    db: &'a mut Db,
    def: DefId,
    file: crate::source::FileId,
    out: Vec<Diagnostic>,
    /// The types known to hold no unsized one, or being looked through.
    sized: HashSet<TyId>,
}

/// How many types may hold one another by value before a type that grows each
/// time is taken to have no end.
const DEEPEST: usize = 64;

impl Check<'_> {
    fn error(&mut self, span: Span, kind: TypeErrorKind) {
        self.out.push(Diagnostic::ty(self.file, span, kind));
    }

    fn error_here(&mut self, kind: TypeErrorKind) {
        let span = self.db.def_span(self.def);
        self.error(span, kind);
    }

    fn env(&self) -> Env {
        Some(self.def)
    }

    fn notes(&mut self, notes: &Notes) {
        self.out.extend_from_slice(&notes.diagnostics);
        for &(span, written) in &notes.written {
            self.written(span, written);
        }
    }

    // ---------------------------------------------------------------------
    // Arguments

    fn written(&mut self, span: Span, written: Written) {
        match written {
            Written::Args { def, args } => {
                self.args(span, def, args, &Subst::of(def, args));
                if matches!(self.db.def(def).kind, DefKind::Struct | DefKind::Union) {
                    let ty = self.db.types.intern(TyKind::Named { def, args });
                    self.sized(span, ty);
                    let ty = self.db.types.erase(ty);
                    let is_open = args.is_empty() || self.db.types.has_params(Arg::Ty(ty));
                    if !is_open && self.db.fields(def).repr.align.is_some() {
                        self.aligned(span, ty);
                    }
                }
            }
            Written::Trait(id) => {
                let trait_ref = self.db.types.trait_ref(id);
                self.args(
                    span,
                    trait_ref.def,
                    trait_ref.args,
                    &Subst::of(trait_ref.def, trait_ref.args),
                );
                self.fixed(span, trait_ref);
            }
            // A vector of `bool` is a mask (spec 5.9.4).
            Written::Lane(ty) => {
                let Some(lane) = self.db.core_def("Lane") else { return };
                let is_mask = self.db.types.kind(ty) == TyKind::Bool;
                if !is_mask && (traits::solve(self.db, self.env(), lane, List::EMPTY, ty) == Answer::No) {
                    let ty = self.db.show(ty);
                    self.error(span, TypeErrorKind::NotALane { ty });
                }
            }
        }
    }

    /// Each argument meets the bound of its parameter, and the `where` holds.
    fn args(&mut self, span: Span, def: DefId, args: List<Arg>, subst: &Subst) {
        let env = self.env();
        let generics = self.db.generics(def);
        let owner = self.db.name_of(def);
        for (index, param) in generics.params.iter().enumerate() {
            let (ParamKind::Type(bounds), Arg::Ty(ty)) = (param.kind, self.db.types.at(args, index)) else {
                continue;
            };
            // A bound that names the type which implements the trait is
            // checked where there is one.
            if self.names_self(Arg::Ty(ty)) && (self.db.def(def).kind == DefKind::Trait) && !self.self_is_known() {
                continue;
            }
            let bounds = subst.bounds(self.db, env, bounds);
            if let Some(bound) = traits::unsatisfied(self.db, env, bounds, ty) {
                let kind = TypeErrorKind::BoundNotMet {
                    ty: self.db.show(ty),
                    bound,
                    param: self.db.text(param.name.name).to_string(),
                    owner: owner.clone(),
                };
                self.error(span, kind);
            }
        }
        // What a trait's `where` says of its `Self` is checked at each impl.
        if self.db.def(def).kind == DefKind::Trait {
            return;
        }
        for &fact in &generics.facts {
            if let Some(fact) = traits::false_fact(self.db, env, subst, fact) {
                self.error(span, TypeErrorKind::FactNotMet { owner: owner.clone(), fact });
            }
        }
        let concrete = !(0..args.len()).any(|index| self.db.types.has_params(self.db.types.at(args, index)));
        if concrete && let Some((parsed, _)) = self.db.decl(def) {
            let file = self.db.def(def).file;
            for &pred in &generics.preds {
                let text = &self.db.sources.get(file).text[parsed.ast[pred].span.range()];
                let what = format!("where {text}");
                self.error(span, TypeErrorKind::NotYet { what });
            }
        }
    }

    fn names_self(&self, arg: Arg) -> bool {
        mentions(&self.db.types, arg, &|param| param.index == GenericId::SELF)
    }

    /// Whether `Self` here is a trait's, which has the trait's bounds.
    fn self_is_known(&self) -> bool {
        let owner = self.db.impl_or_trait(self.def).unwrap_or(self.def);
        self.db.def(owner).kind == DefKind::Trait
    }

    /// The types that a trait reference fixes meet what the trait declares.
    fn fixed(&mut self, span: Span, trait_ref: super::ty::TraitRef) {
        let env = self.env();
        for index in 0..trait_ref.fixed.len() {
            let (item, arg) = self.db.types.at(trait_ref.fixed, index);
            let (ConstKind::Type { bounds, .. }, Arg::Ty(ty)) = (self.db.const_item(item).kind, arg) else {
                continue;
            };
            let bounds = Subst::of(trait_ref.def, trait_ref.args).bounds(self.db, env, bounds);
            let about_self = (0..bounds.traits.len()).any(|index| {
                let bound = self.db.types.trait_ref(self.db.types.at(bounds.traits, index));
                self.db.types.list(bound.args).iter().any(|&arg| self.names_self(arg))
            });
            if about_self {
                continue;
            }
            if let Some(bound) = traits::unsatisfied(self.db, env, bounds, ty) {
                let kind = TypeErrorKind::ValueBound {
                    ty: self.db.show(ty),
                    bound,
                    name: self.db.name_of(item),
                };
                self.error(span, kind);
            }
        }
    }

    // ---------------------------------------------------------------------
    // Fields

    fn fields(&mut self, kind: DefKind, fields: &Fields) {
        let own_args = self.db.identity_args(self.def);
        let own = self.db.types.intern(TyKind::Named { def: self.def, args: own_args });
        if let Some(path) = self.held_by_itself(own) {
            let name = self.db.name_of(self.def);
            self.error_here(TypeErrorKind::InfiniteSize { name, path });
            return;
        }
        if (kind == DefKind::Struct)
            && let Some(backing) = fields.backing
        {
            self.packed(fields, backing);
        } else {
            self.discarded(fields);
        }
        let Some(span) = fields.repr.span else { return };
        let fits = match kind {
            DefKind::Struct => fields.backing.is_none(),
            _ => values::is_all_void(self.db, self.def),
        };
        if !fits {
            self.error(span, TypeErrorKind::ReprHere);
        } else if own_args.is_empty() {
            self.aligned(span, own);
        }
    }

    /// `ty`, which has no parameters, can have the alignment it is declared
    /// with.
    fn aligned(&mut self, span: Span, ty: TyId) {
        let kind = match self.db.layout(ty) {
            Err(NoLayout::NotAPower { ty: of, align }) if of == ty => {
                TypeErrorKind::AlignNotAPower { align: align.to_string() }
            }
            Err(NoLayout::TooSmall { ty: of, align, natural }) if of == ty => {
                let ty = self.db.show(ty);
                TypeErrorKind::AlignTooSmall { ty, align, natural }
            }
            _ => return,
        };
        self.error(span, kind);
    }

    /// The way from the declared type to itself by what it holds by value
    /// (spec 5.3.5), or to a type that only ever grows.
    fn held_by_itself(&mut self, own: TyId) -> Option<String> {
        let mut path = vec![own];
        let mut done: Vec<TyId> = Vec::new();
        let found = self.holds(own, &mut path, &mut done)?;
        let names: Vec<String> = found.into_iter().map(|ty| format!("`{}`", self.db.show(ty))).collect();
        Some(names.join(" holds "))
    }

    fn holds(&mut self, own: TyId, path: &mut Vec<TyId>, done: &mut Vec<TyId>) -> Option<Vec<TyId>> {
        let ty = path[path.len() - 1];
        for held in kinds::held_by_value(self.db, Some(self.def), ty) {
            let mut way = path.clone();
            way.push(held);
            if held == own {
                return Some(way);
            }
            let is_own = |ty| matches!(self.db.types.kind(ty), TyKind::Named { def, .. } if def == self.def);
            if path.len() > DEEPEST {
                // The start of a way that comes back to this type, ever larger.
                let again = way.iter().skip(1).position(|&ty| is_own(ty));
                return again.map(|index| way[..=(index + 1)].to_vec());
            }
            if path.contains(&held) || done.contains(&held) {
                continue;
            }
            path.push(held);
            let found = self.holds(own, path, done);
            path.pop();
            if found.is_some() {
                return found;
            }
            // One left because it was too deep may be reached by less.
            if path.len() < DEEPEST {
                done.push(held);
            }
        }
        None
    }

    /// The fields of a packed struct fill its backing type (spec 5.8).
    fn packed(&mut self, fields: &Fields, backing: TyId) {
        if fields.linear {
            self.error_here(TypeErrorKind::PackedLinear);
        }
        let mut found = 0;
        for field in &fields.fields {
            match kinds::packed_width(self.db, field.ty) {
                Some(width) => found += width,
                None if self.db.types.has_error(Arg::Ty(field.ty)) => return,
                None => {
                    let ty = self.db.show(field.ty);
                    self.error(field.span, TypeErrorKind::PackedField { ty });
                    return;
                }
            }
        }
        let expected = kinds::packed_width(self.db, backing).unwrap_or(0);
        if found != expected {
            let ty = self.db.show(backing);
            self.error_here(TypeErrorKind::PackedWidth { ty, expected, found });
        }
    }

    /// A field that nothing can discard needs a destructor around it, or a
    /// `linear` type (spec 10.3.6).
    fn discarded(&mut self, fields: &Fields) {
        let (Some(discard), Some(drop)) = (self.db.core_def("Discard"), self.db.core_def("Drop")) else {
            return;
        };
        if fields.linear || traits::impl_for(self.db, drop, self.def).is_some() {
            return;
        }
        for field in &fields.fields {
            // A field whose kind follows an argument is no mistake (spec
            // 10.3.8), so what an argument decides is taken to be a type that
            // can be discarded.
            let void = self.db.types.intern(TyKind::Void);
            let ty = Easy { types: &mut self.db.types, void }.fold_ty(field.ty);
            let no_tag = fields.raw && {
                let copy = self.db.core_def("Copy");
                copy.is_some_and(|copy| traits::solve(self.db, None, copy, List::EMPTY, ty) == Answer::No)
            };
            if no_tag || (traits::solve(self.db, None, discard, List::EMPTY, ty) == Answer::No) {
                let (name, ty) = (self.db.name_of(self.def), self.db.show(field.ty));
                self.error(field.span, TypeErrorKind::NotDiscarded { name, ty });
            }
        }
    }

    /// `ty`, written with arguments, holds no unsized type by value (spec
    /// 5.2.14).
    fn sized(&mut self, span: Span, ty: TyId) {
        let mut left = DEEPEST * DEEPEST;
        if let Some(part) = self.unsized_part(ty, &mut left) {
            // The types on the way to it were taken to be sized.
            self.sized.clear();
            let (ty, part) = (self.db.show(ty), self.db.show(part));
            self.error(span, TypeErrorKind::HoldsUnsized { ty, part });
        }
    }

    /// The unsized type that `ty` holds, looking through at most `left` types,
    /// since a type can hold others without end behind pointers.
    fn unsized_part(&mut self, ty: TyId, left: &mut usize) -> Option<TyId> {
        if (*left == 0) || !self.sized.insert(ty) {
            return None;
        }
        *left -= 1;
        let held = match self.db.types.kind(ty) {
            TyKind::Str | TyKind::Slice(_) | TyKind::Any { .. } => return Some(ty),
            TyKind::Ref { to, .. } | TyKind::Raw { to, .. } => match self.db.types.kind(to) {
                TyKind::Str | TyKind::Any { .. } => return None,
                TyKind::Slice(elem) => vec![elem],
                _ => vec![to],
            },
            _ => kinds::held_by_value(self.db, Some(self.def), ty),
        };
        held.into_iter()
            .find_map(|ty| hex_syntax::stack::deep(|| self.unsized_part(ty, left)))
    }

    // ---------------------------------------------------------------------
    // Constants and statics

    fn constant(&mut self, kind: DefKind, item: ConstKind) {
        let env = self.env();
        match item {
            ConstKind::Type { bounds, value: Some(value), .. } => {
                if let Some(bound) = traits::unsatisfied(self.db, env, bounds, value) {
                    let name = self.db.name_of(self.def);
                    let ty = self.db.show(value);
                    self.error_here(TypeErrorKind::ValueBound { ty, bound, name });
                }
            }
            ConstKind::Value { ty, .. } => {
                if (kind == DefKind::Static)
                    && let Some(sync) = self.db.core_def("Sync")
                    && (traits::solve(self.db, env, sync, List::EMPTY, ty) == Answer::No)
                {
                    let ty = self.db.show(ty);
                    self.error_here(TypeErrorKind::StaticNotSync { ty });
                } else if (kind == DefKind::Const)
                    && let Some(discard) = self.db.core_def("Discard")
                    && (traits::solve(self.db, env, discard, List::EMPTY, ty) == Answer::No)
                {
                    let ty = self.db.show(ty);
                    self.error_here(TypeErrorKind::LinearConst { ty });
                }
            }
            _ => {}
        }
    }
}

/// Puts `void` in place of every type that depends on an argument and is known
/// only by its bounds.
struct Easy<'t> {
    types: &'t mut Types,
    void: TyId,
}

impl Fold for Easy<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.types.has_params(Arg::Ty(ty)) {
            return ty;
        }
        match self.types.kind(ty) {
            TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } => self.void,
            kind => {
                let kind = fold_kind(self, kind);
                self.types.intern(kind)
            }
        }
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        origin
    }
}
