//! The rules one declaration must follow, checked once what it says is known.
//! What it is written with is checked here too: an argument against the bound
//! of its parameter, which can need every impl of the program.

use hex_syntax::{
    ast::{Ident, ItemKind},
    list::List,
    span::Span,
    symbol::Symbol,
};

use super::{
    TypeErrorKind, ffi, impls,
    items::{ConstKind, FieldTy, Fields, Notes, ParamKind, Signature, Written},
    kinds,
    layout::NoLayout,
    sized,
    subst::{Fit, Match, Subst, mentions},
    traits::{self, Env},
    ty::{Arg, GenericId, TraitRefId, TyId, TyKind},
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
    let mut check = Check { file: db.def(def).file, def, out: Vec::new(), db };
    let generics = check.db.generics(def);
    check.notes(&generics.notes);
    match kind {
        DefKind::Fn => {
            let signature = check.db.signature(def);
            check.notes(&signature.notes);
            check.foreign_fn(&signature);
            check.type_fn(&signature);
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
        DefKind::Foreign => {
            if let Some((_, ItemKind::Foreign(block))) = check.db.decl(def) {
                check.abi(block.abi);
            }
        }
        DefKind::Module | DefKind::ForeignType => {}
    }
    check.out
}

/// The errors that lowering part of the body of `def` found, and those in how
/// the types there are written.
pub(crate) fn written(db: &mut Db, def: DefId, notes: &Notes) -> Vec<Diagnostic> {
    if notes.diagnostics.is_empty() && notes.written.is_empty() {
        return Vec::new();
    }
    let mut check = Check { file: db.def(def).file, def, out: Vec::new(), db };
    check.notes(notes);
    check.out
}

/// What is wrong with the arguments `args` that `from` calls `def` with, for its
/// parameters known at compile time.
pub(crate) fn call(db: &mut Db, from: DefId, def: DefId, args: List<Arg>) -> Vec<Diagnostic> {
    let span = db.def_span(from);
    let mut check = Check {
        file: db.def(from).file,
        def: from,
        out: Vec::new(),
        db,
    };
    check.args(span, def, args, &Subst::of(def, args));
    check.out
}

struct Check<'a> {
    db: &'a mut Db,
    def: DefId,
    file: crate::source::FileId,
    out: Vec<Diagnostic>,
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
        Some(self.db.env_of(self.def))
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
                    // What its fields need is computed for this place.
                    let fields: Vec<TyId> = self.db.fields(def).fields.iter().map(|field| field.ty).collect();
                    for ty in fields {
                        if self.db.types.has_calls(Arg::Ty(ty)) {
                            Subst::of(def, args).ty(self.db, self.env(), ty);
                        }
                    }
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
            Written::Implements { of, by } => {
                let trait_ref = self.db.types.trait_ref(by);
                if let Some(is_known) = traits::unmet(self.db, self.env(), trait_ref, of) {
                    let bound = traits::Unmet { bound: self.db.show_trait(trait_ref), is_known };
                    let ty = self.db.show(of);
                    self.error(span, TypeErrorKind::NotImplemented { ty, bound });
                }
            }
            Written::Bounds(traits) => {
                if let Some(kind) = self.db.fixed_twice(self.env(), traits) {
                    self.error(span, kind);
                }
            }
            Written::Foreign { params, ret } => {
                for index in 0..params.len() {
                    let ty = self.db.types.at(params, index);
                    self.crosses(span, ty, false);
                }
                self.crosses(span, ret, true);
            }
            // A vector of `bool` is a mask (spec 5.9.4).
            Written::Lane(ty) => {
                let Some(lane) = self.db.core_def("Lane") else { return };
                let is_mask = self.db.types.kind(ty) == TyKind::Bool;
                if !is_mask && !traits::implements(self.db, self.env(), lane, ty) {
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
                    owner: self.db.name_of(def),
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
                self.error(span, TypeErrorKind::FactNotMet { owner: self.db.name_of(def), fact });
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
            } else if sized::lacks(self.db, env, item, ty) {
                let (ty, name) = (self.db.show(ty), self.db.name_of(item));
                self.error(
                    span,
                    TypeErrorKind::ValueBound {
                        ty,
                        bound: traits::Unmet { bound: "Sized".to_string(), is_known: true },
                        name,
                    },
                );
            }
        }
    }

    // ---------------------------------------------------------------------
    // Foreign code

    fn abi(&mut self, abi: Ident) {
        if let Some(kind) = self.db.unknown_abi(abi.name) {
            self.error(abi.span, kind);
        }
    }

    /// What a function says of the types that it gives holds without their origins, which
    /// are those of its arguments (spec 7.6.10, 10.15.11).
    fn type_fn(&mut self, signature: &Signature) {
        let TyKind::Type(bounds) = self.db.types.kind(signature.ret) else { return };
        if bounds.outlives.is_empty() {
            return;
        }
        let Some((parsed, ItemKind::Fn(decl))) = self.db.decl(self.def) else { return };
        if let Some(ret) = decl.ret {
            self.error(parsed.ast[ret].span, TypeErrorKind::ComputedOutlives);
        }
    }

    /// A function with a calling convention passes only what foreign code can
    /// take (spec 10.22.1, 10.22.2).
    fn foreign_fn(&mut self, signature: &Signature) {
        if signature.marks.abi.is_none() {
            return;
        }
        let Some((parsed, ItemKind::Fn(decl))) = self.db.decl(self.def) else { return };
        let ast = &parsed.ast;
        if let Some(abi) = decl.quals.abi {
            self.abi(abi);
        }
        let params = decl.runtime_params(ast).map(|param| param.ty);
        for (written, ty) in params.zip(signature.params.iter().copied()) {
            self.crosses(written.map_or(decl.name.span, |ty| ast[ty].span), ty, false);
        }
        if let Some(ret) = decl.ret {
            self.crosses(ast[ret].span, signature.ret, true);
        }
        if self.db.foreign_abi(self.def).is_some() {
            let generics = self.db.generics(self.def);
            for param in &generics.params {
                if !matches!(param.kind, ParamKind::Origin { .. }) {
                    self.error(param.name.span, TypeErrorKind::GenericForeign);
                }
            }
        }
    }

    /// `ty` is passed to foreign code or given back by it.
    fn crosses(&mut self, span: Span, ty: TyId, is_result: bool) {
        let kind = self.db.types.kind(ty);
        let is_right = match kind {
            TyKind::Void | TyKind::Never => is_result,
            TyKind::Array(..) => false,
            _ => ffi::is_safe(self.db, self.env(), ty),
        };
        if !is_right {
            let ty = self.db.show(ty);
            self.error(span, TypeErrorKind::NotFfiSafe { ty });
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
        self.field_sizes(own, &fields.fields);
        if (kind == DefKind::Struct)
            && let Some(backing) = fields.backing
        {
            self.packed(fields, backing);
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

    /// What each of the fields of the type `own` holds by value has a size. That of a
    /// parameter is asked for where the type is used, and that of what a function computes
    /// from one has to be said by the function (spec 5.2.16).
    fn field_sizes(&mut self, own: TyId, fields: &[FieldTy]) {
        let before = self.out.len();
        for (index, field) in fields.iter().enumerate() {
            // What is wrong with the type as it is written comes after the name, and is said.
            let end = fields.get(index + 1).map_or(u32::MAX, |next| next.span.start);
            let is_reported =
                (self.out[..before].iter()).any(|error| (field.span.start..end).contains(&error.span.start));
            if !is_reported && !self.db.types.has_error(Arg::Ty(field.ty)) {
                self.has_size(field.span, own, field.ty);
            }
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
        let mut found = 0;
        for field in &fields.fields {
            // A `drop` borrows its value, and a field has no place to borrow.
            if traits::has_drop(self.db, field.ty) {
                let ty = self.db.show(field.ty);
                self.error(field.span, TypeErrorKind::PackedDrop { ty });
                return;
            }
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

    /// `ty`, written with arguments, holds no unsized type by value (spec
    /// 5.2.14).
    fn sized(&mut self, span: Span, ty: TyId) {
        if self.db.sized.contains(&ty) {
            return;
        }
        self.has_size(span, ty, ty);
    }

    /// `held`, which `ty` holds, has a size, and so has all that it holds by value.
    fn has_size(&mut self, span: Span, ty: TyId, held: TyId) {
        if let Some(part) = sized::missing(self.db, self.env(), held, true) {
            let is_param = !kinds::is_unsized(self.db, part);
            let (ty, part) = (self.db.show(ty), self.db.show(part));
            self.error(
                span,
                match is_param {
                    true => TypeErrorKind::MayHoldUnsized { ty, part },
                    false => TypeErrorKind::HoldsUnsized { ty, part },
                },
            );
        }
    }

    // ---------------------------------------------------------------------
    // Constants and statics

    fn constant(&mut self, kind: DefKind, item: ConstKind) {
        let env = self.env();
        if self.db.has_attr(self.def, "config") {
            let is_right = match item {
                ConstKind::Value { ty, .. } => self.db.types.error_in(ty).is_some() || self.db.is_settable(ty),
                ConstKind::Failed(_) => true,
                ConstKind::Type { .. } | ConstKind::Inferred => false,
            };
            if !is_right {
                self.error_here(TypeErrorKind::NotSettable);
            }
        }
        match item {
            ConstKind::Type { bounds, value: Some(value), .. } => {
                if let Some(bound) = traits::unsatisfied(self.db, env, bounds, value) {
                    let name = self.db.name_of(self.def);
                    let ty = self.db.show(value);
                    self.error_here(TypeErrorKind::ValueBound { ty, bound, name });
                }
            }
            ConstKind::Value { ty, .. } if self.db.foreign_abi(self.def).is_some() => {
                let span = self.db.def_span(self.def);
                if !ffi::is_safe(self.db, env, ty) {
                    let ty = self.db.show(ty);
                    self.error(span, TypeErrorKind::NotFfiSafe { ty });
                }
            }
            ConstKind::Value { ty, .. } if (kind == DefKind::Static) && self.db.is_comptime_only(ty) => {
                let ty = self.db.show(ty);
                self.error_here(TypeErrorKind::StaticComptime { ty });
            }
            ConstKind::Value { ty, .. } => {
                // Each thread has its own of a static that is thread-local, so
                // that may have any type (spec 10.18.8).
                if (kind == DefKind::Static)
                    && !self.db.has_attr(self.def, "thread_local")
                    && let Some(sync) = self.db.core_def("Sync")
                    && !traits::implements(self.db, env, sync, ty)
                {
                    let ty = self.db.show(ty);
                    self.error_here(TypeErrorKind::StaticNotSync { ty });
                }
            }
            _ => {}
        }
    }
}

impl Db {
    /// The error for a calling convention that there is not.
    pub(crate) fn unknown_abi(&self, abi: Symbol) -> Option<TypeErrorKind> {
        // The parser reports one that is missing.
        match self.text(abi) {
            "C" | "<missing>" => None,
            name => Some(TypeErrorKind::UnknownAbi { abi: name.to_string() }),
        }
    }

    /// What is wrong with `traits`, which are listed together, when they fix a constant in
    /// two ways, with those they require (spec 6.1.6).
    pub(crate) fn fixed_twice(&mut self, env: Env, traits: List<TraitRefId>) -> Option<TypeErrorKind> {
        let show = |db: &Db, arg: Arg| match arg {
            Arg::Ty(ty) => db.show(ty),
            Arg::Value(value) => db.show_value(value),
            Arg::Origin(_) => String::new(),
        };
        // What a trait says of the type that implements it is the same for
        // each of them, whatever the type is.
        let never = self.types.intern(TyKind::Never);
        let mut fixed: Vec<(List<Arg>, DefId, Arg)> = Vec::new();
        for bound in traits::elaborate(self, env, traits, never) {
            for index in 0..bound.fixed.len() {
                let (item, arg) = self.types.at(bound.fixed, index);
                let before = fixed.iter().find(|(args, other, _)| {
                    (*other == item) && (Match::new(&mut self.types).args(*args, bound.args) == Fit::Yes)
                });
                match before.copied() {
                    Some((_, _, first)) if Match::new(&mut self.types).arg(first, arg) == Fit::No => {
                        return Some(TypeErrorKind::FixedTwice {
                            name: self.name_of(item),
                            first: show(self, first),
                            second: show(self, arg),
                        });
                    }
                    Some(_) => {}
                    None => fixed.push((bound.args, item, arg)),
                }
            }
        }
        None
    }
}
