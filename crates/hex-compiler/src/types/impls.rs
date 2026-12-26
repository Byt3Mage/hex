//! The impls of a program: the table that finds one by its trait and the
//! constructor of its type, and the rules an impl must follow (spec 6.2,
//! 10.3, 10.5, 10.13, 10.17.9).

use hex_syntax::{
    ast::{ExprId, ItemKind},
    fx::{HashMap, HashSet},
    list::List,
    span::Span,
    symbol::Symbol,
};

use super::{
    TypeErrorKind,
    items::{ConstKind, Fact, ImplHeader, ParamKind, Signature},
    kinds, sized,
    subst::{Fit, Match, Subst, mentions},
    table,
    traits::{self, Answer, Env},
    ty::{Arg, Bounds, Field, Fold, GenericId, Origin, OriginPart, TraitRef, TyId, TyKind, Types, ValueId, fold_kind},
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind},
};

/// A type constructor (spec 6.2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Head {
    /// A type with no parts.
    Whole(TyId),
    Ref {
        mutable: bool,
    },
    Raw {
        mutable: bool,
    },
    Own,
    Slice,
    Array,
    Simd,
    Named(DefId),
    /// An anonymous struct or union, by the names of its fields in order.
    Record {
        union: bool,
        names: List<Field>,
    },
    Any,
}

/// The constructor of `ty`. `None` when no impl can be for it.
pub fn head_of(types: &mut Types, ty: TyId) -> Option<Head> {
    Some(match types.kind(ty) {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Void
        | TyKind::Never
        | TyKind::Str
        | TyKind::Int { .. }
        | TyKind::Size { .. }
        | TyKind::Float { .. } => Head::Whole(ty),
        TyKind::Ref { mutable, .. } => Head::Ref { mutable },
        TyKind::Raw { mutable, .. } => Head::Raw { mutable },
        TyKind::Own(_) => Head::Own,
        TyKind::Slice(_) => Head::Slice,
        TyKind::Array(..) => Head::Array,
        TyKind::Simd(..) => Head::Simd,
        TyKind::Named { def, .. } => Head::Named(def),
        TyKind::Record { union, fields } => {
            let names: Vec<Field> = types.list(fields).iter().map(|&(name, _)| name).collect();
            Head::Record { union, names: types.list_of(&names) }
        }
        TyKind::Any { .. } => Head::Any,
        TyKind::Module
        | TyKind::Type(_)
        | TyKind::Fn { .. }
        | TyKind::Param(_)
        | TyKind::Assoc { .. }
        | TyKind::Opaque { .. }
        | TyKind::Call { .. }
        | TyKind::Closure { .. }
        | TyKind::FnDef { .. }
        | TyKind::Carried(_)
        | TyKind::Var { .. }
        | TyKind::Error(_) => return None,
    })
}

/// Every impl of a program. Each list is in the order of declaration.
#[derive(Debug, Default)]
pub struct ImplTable {
    /// The impls of a trait for a constructor.
    pub of_trait: HashMap<(DefId, Head), Vec<DefId>>,
    /// The impls of any trait for a constructor.
    pub for_head: HashMap<Head, Vec<DefId>>,
    pub inherent: HashMap<Head, Vec<DefId>>,
    /// The impls that are only allowed because no package depends on theirs,
    /// which no other package sees (spec 6.2.5, 6.2.9).
    pub loose: HashSet<DefId>,
}

pub(crate) fn table(db: &mut Db, impls: &[DefId]) -> ImplTable {
    let mut table = ImplTable::default();
    for &def in impls {
        let header = db.impl_header(def);
        let Some(head) = head_of(&mut db.types, header.self_ty) else { continue };
        if let Some(trait_ref) = header.trait_ref {
            if !has_owner(db, def, trait_ref, head) {
                table.loose.insert(def);
            }
            table.of_trait.entry((trait_ref.def, head)).or_default().push(def);
            table.for_head.entry(head).or_default().push(def);
        } else if header.inherent {
            table.inherent.entry(head).or_default().push(def);
        }
    }
    table
}

/// Whether the package of the impl `def` declares its trait, its type, or a
/// type given to the trait which holds every parameter of the impl (spec
/// 6.2.5).
fn has_owner(db: &mut Db, def: DefId, trait_ref: TraitRef, head: Head) -> bool {
    let package = db.def(def).package;
    let is_own = |db: &Db, other: DefId| db.def(other).package == package;
    if is_own(db, trait_ref.def) || matches!(head, Head::Named(ty) if is_own(db, ty)) {
        return true;
    }
    let count = db.param_shapes(def).len();
    db.types.list(trait_ref.args).iter().any(|&arg| {
        let Arg::Ty(ty) = arg else { return false };
        let is_own = matches!(db.types.kind(ty), TyKind::Named { def, .. } if is_own(db, def));
        is_own
            && (0..count as u32).all(|index| {
                let param = GenericId { owner: def, index };
                mentions(&db.types, arg, &|own| own == param)
            })
    })
}

/// Matches the impl `def` against `ty` and the trait arguments `args`, none
/// for an inherent impl. Gives the arguments for the impl's parameters, when
/// they are known, and the trait's there.
pub fn matched(db: &mut Db, env: Env, def: DefId, ty: TyId, args: List<Arg>) -> Option<(Option<List<Arg>>, List<Arg>)> {
    let header = db.impl_header(def);
    let generics = db.generics(def);
    let params = &generics.params;
    let header_args = header.trait_ref.map_or(List::EMPTY, |trait_ref| trait_ref.args);
    let covers_all = covers_all(&db.types, header.self_ty, ty);
    let mut matching = Match::binding(&mut db.types, def, params.len());
    let fit = if covers_all { Fit::Yes } else { matching.ty(header.self_ty, ty) };
    let fit = fit.and(matching.args(header_args, args));
    if fit == Fit::No {
        return None;
    }
    let is_origin = |index: usize| matches!(params[index].kind, ParamKind::Origin { .. });
    let Some(impl_args) = matching.finish(is_origin) else { return Some((None, args)) };
    let trait_args = header_args_with(db, env, &header, def, impl_args);
    // An associated type in the header is known only now.
    if (fit == Fit::Maybe) && (Match::new(&mut db.types).args(args, trait_args) == Fit::No) {
        return None;
    }
    Some((Some(impl_args), trait_args))
}

/// Whether the impl is for the bare `any`, which covers every `any(...)`.
fn covers_all(types: &Types, self_ty: TyId, ty: TyId) -> bool {
    matches!(
        (types.kind(self_ty), types.kind(ty)),
        (TyKind::Any { .. }, TyKind::Any { .. })
    )
}

fn header_args_with(db: &mut Db, env: Env, header: &ImplHeader, def: DefId, impl_args: List<Arg>) -> List<Arg> {
    match header.trait_ref {
        Some(trait_ref) => Subst::of(def, impl_args).trait_ref(db, env, trait_ref).args,
        None => List::EMPTY,
    }
}

/// Matches the impl `def` of a trait against `ty` alone. Gives the trait's
/// arguments, when the type tells them.
pub fn matched_any(db: &mut Db, env: Env, def: DefId, ty: TyId) -> Option<Option<List<Arg>>> {
    let header = db.impl_header(def);
    let generics = db.generics(def);
    let params = &generics.params;
    let covers_all = covers_all(&db.types, header.self_ty, ty);
    let mut matching = Match::binding(&mut db.types, def, params.len());
    if !covers_all && (matching.ty(header.self_ty, ty) == Fit::No) {
        return None;
    }
    let is_origin = |index: usize| matches!(params[index].kind, ParamKind::Origin { .. });
    let impl_args = matching.finish(is_origin);
    Some(impl_args.map(|impl_args| header_args_with(db, env, &header, def, impl_args)))
}

// -------------------------------------------------------------------------
// The rules

/// Every error about the impl `def`, but for those of lowering its parts.
pub(crate) fn check(db: &mut Db, def: DefId) -> Vec<Diagnostic> {
    let Some((parsed, ItemKind::Impl(decl))) = db.decl(def) else { return Vec::new() };
    let header = db.impl_header(def);
    if db.types.has_error(Arg::Ty(header.self_ty)) {
        return Vec::new();
    }
    let span = |expr: ExprId| parsed.ast[expr].span;
    let mut check = Check {
        def,
        self_ty: header.self_ty,
        ty_span: span(decl.self_ty),
        trait_span: decl.trait_ref.map_or(span(decl.self_ty), span),
        out: Vec::new(),
        db,
    };
    let Some(head) = check.head(&header) else { return check.out };
    match header.trait_ref {
        Some(trait_ref) => check.trait_impl(trait_ref, head, header.is_unsafe),
        None if header.inherent => check.inherent(head, header.is_unsafe),
        None => {}
    }
    check.out
}

struct Check<'a> {
    db: &'a mut Db,
    def: DefId,
    self_ty: TyId,
    ty_span: Span,
    /// Where the trait is written; the type for an inherent impl.
    trait_span: Span,
    out: Vec<Diagnostic>,
}

impl Check<'_> {
    fn error(&mut self, span: Span, kind: TypeErrorKind) {
        let file = self.db.def(self.def).file;
        self.out.push(Diagnostic::ty(file, span, kind));
    }

    /// Reports `kind` at the name of the member `def`.
    fn error_at(&mut self, def: DefId, kind: TypeErrorKind) {
        let span = self.db.def_span(def);
        self.error(span, kind);
    }

    fn env(&self) -> Env {
        Some(self.def)
    }

    /// The constructor the impl is for, when its shape is allowed and every
    /// parameter gets a value (spec 6.2.2, 10.13.3).
    fn head(&mut self, header: &ImplHeader) -> Option<Head> {
        let mut used: Vec<GenericId> = Vec::new();
        let mut fixed_origin = false;
        let kind = self.db.types.kind(self.self_ty);
        let mut plain = true;
        let is_any = matches!(kind, TyKind::Any { .. });
        if let TyKind::Any { traits, .. } = kind {
            plain = traits.is_empty();
        }
        let def = self.def;
        let types = &self.db.types;
        if !is_any {
            types.each_part(kind, &mut |part| match as_param(types, part) {
                Some(param) if (param.owner == def) && !used.contains(&param) => used.push(param),
                _ => match part {
                    Arg::Origin(origin) => {
                        let own = |part: &OriginPart| matches!(part, OriginPart::Fresh { .. });
                        fixed_origin |= !types.list(origin).iter().all(own);
                    }
                    _ => plain = false,
                },
            });
        }
        let head = head_of(&mut self.db.types, self.self_ty);
        let Some(head) = head.filter(|_| plain) else {
            let ty = self.db.show(self.self_ty);
            self.error(self.ty_span, TypeErrorKind::ImplHead { ty });
            return None;
        };
        if let Some(trait_ref) = header.trait_ref {
            for index in 0..trait_ref.args.len() {
                let arg = self.db.types.at(trait_ref.args, index);
                params_given(&self.db.types, arg, &mut used);
                fixed_origin |= holds_static(&self.db.types, arg);
            }
        }
        if fixed_origin {
            self.error(self.ty_span, TypeErrorKind::ImplOrigin);
        }
        let params = self.db.generics(self.def);
        for (index, param) in params.params.iter().enumerate() {
            let id = GenericId { owner: self.def, index: index as u32 };
            if !used.contains(&id) {
                let name = self.db.text(param.name.name).to_string();
                self.error(param.name.span, TypeErrorKind::UnusedImplParam { name });
            }
        }
        Some(head)
    }

    /// Whether the type is declared in the package of the impl.
    fn owns_type(&self, head: Head) -> bool {
        matches!(head, Head::Named(ty) if self.db.def(ty).package == self.db.def(self.def).package)
    }

    // ---------------------------------------------------------------------
    // Inherent impls

    fn inherent(&mut self, head: Head, is_unsafe: bool) {
        if is_unsafe {
            self.error(self.ty_span, TypeErrorKind::NoUnsafe);
        }
        let package = self.db.def(self.def).package;
        let core_type = !matches!(head, Head::Named(_)) && (package == Db::CORE);
        if !self.owns_type(head) && !core_type {
            self.error(self.ty_span, TypeErrorKind::InherentOrphan);
            return;
        }
        // Spec 6.2.8.
        let table = self.db.impl_table();
        let all = table.inherent.get(&head).into_iter().flatten();
        let mut earlier: Vec<Symbol> = Vec::new();
        for &other in all.take_while(|&&other| other != self.def) {
            for member in self.db.members(other) {
                earlier.extend(self.db.def(member).name.map(|name| name.name));
            }
        }
        for member in self.db.members(self.def) {
            if let Some(name) = self.db.def(member).name
                && earlier.contains(&name.name)
            {
                let name = self.db.name_of(member);
                self.error_at(member, TypeErrorKind::InherentDuplicate { name });
            }
        }
    }

    // ---------------------------------------------------------------------
    // Impls of a trait

    fn trait_impl(&mut self, trait_ref: TraitRef, head: Head, is_unsafe: bool) {
        if self.db.core_name(trait_ref.def).is_some_and(kinds::is_compiler_only) {
            let trait_name = self.db.name_of(trait_ref.def);
            self.error(self.trait_span, TypeErrorKind::CompilerOnly { trait_name });
            return;
        }
        if !self.may_implement(trait_ref, head) {
            return;
        }
        match (self.db.trait_item(trait_ref.def).is_unsafe, is_unsafe) {
            (true, false) => {
                let trait_name = self.db.name_of(trait_ref.def);
                self.error(self.trait_span, TypeErrorKind::NeedsUnsafe { trait_name });
            }
            (false, true) => self.error(self.trait_span, TypeErrorKind::NoUnsafe),
            _ => {}
        }
        if self.conflicts(trait_ref, head) {
            return;
        }
        self.members(trait_ref);
        self.trait_where(trait_ref);
        self.supertraits(trait_ref);
        match self.db.core_name(trait_ref.def) {
            Some("Copy") => self.copy(head),
            Some("Bits") => self.bits(head),
            Some("Drop") => self.drop(head),
            _ => {}
        }
    }

    /// Whether the package of the impl may have it, which is reported when it
    /// may not (spec 6.2.5).
    fn may_implement(&mut self, trait_ref: TraitRef, head: Head) -> bool {
        let package = self.db.def(self.def).package;
        if self.db.core_name(trait_ref.def).is_some_and(kinds::is_owners_only) {
            let owned = self.owns_type(head);
            if !owned {
                let trait_name = self.db.name_of(trait_ref.def);
                self.error(self.trait_span, TypeErrorKind::NotTheOwner { trait_name });
            }
            return owned;
        }
        let is_loose = self.db.impl_table().loose.contains(&self.def);
        if is_loose && let Some(user) = self.db.user_of(package) {
            let user = self.db.text(self.db.package(user).name).to_string();
            let trait_name = self.db.name_of(trait_ref.def);
            self.error(self.trait_span, TypeErrorKind::Orphan { trait_name, user });
            return false;
        }
        true
    }

    /// The type implements what the trait requires of it.
    fn supertraits(&mut self, trait_ref: TraitRef) {
        let env = self.env();
        for sup in traits::supertraits(self.db, env, trait_ref, self.self_ty) {
            if traits::unmet(self.db, env, sup, self.self_ty).is_some() {
                let kind = TypeErrorKind::MissingSuper {
                    ty: self.db.show(self.self_ty),
                    needed: self.db.show_trait(sup),
                    trait_name: self.db.name_of(trait_ref.def),
                };
                self.error(self.trait_span, kind);
            }
        }
    }

    /// Reports another implementation that this one overlaps: the compiler's,
    /// or an impl before it (spec 6.2.4).
    fn conflicts(&mut self, trait_ref: TraitRef, head: Head) -> bool {
        if self.compiler_implements(trait_ref, head) {
            let (trait_name, ty) = (self.db.name_of(trait_ref.def), self.db.show(self.self_ty));
            self.error(self.trait_span, TypeErrorKind::CompilerImpl { trait_name, ty });
            return true;
        }
        let table = self.db.impl_table();
        let all = table.of_trait.get(&(trait_ref.def, head)).into_iter().flatten();
        for &other in all.take_while(|&&other| other != self.def) {
            let Some(before) = self.db.impl_header(other).trait_ref else { continue };
            let mut overlap = Match::overlap(&mut self.db.types, self.def, other);
            if overlap.args(before.args, trait_ref.args) != Fit::No {
                let (trait_name, ty) = (self.db.name_of(trait_ref.def), self.db.show(self.self_ty));
                self.error(self.trait_span, TypeErrorKind::Overlap { trait_name, ty });
                return true;
            }
        }
        false
    }

    fn compiler_implements(&mut self, trait_ref: TraitRef, head: Head) -> bool {
        let kind = self.db.types.kind(self.self_ty);
        // A trait object implements every trait it can dispatch, so an impl
        // for all of them overlaps the one for this trait (spec 10.13.8).
        if head == Head::Any {
            let own = self.db.types.intern_trait_ref(trait_ref);
            let traits = self.db.types.list_of(&[own]);
            let (def, args) = (trait_ref.def, trait_ref.args);
            return traits::undispatched(self.db, None, traits, def, args, self.self_ty).is_none();
        }
        let Some(name) = self.db.core_name(trait_ref.def) else { return false };
        if table::row(name, kind).is_some() {
            return true;
        }
        match name {
            "Copy" | "Bits" => {
                let answer = kinds::solve_by_rule(self.db, Some(self.def), trait_ref.def, List::EMPTY, self.self_ty);
                matches!(answer, Some(Answer::Yes(_)))
            }
            // An impl of a stronger call trait gives this one too (spec 6.5.5).
            "CallMut" => self.is_implied(&["Call"], trait_ref, head),
            "CallOnce" => self.is_implied(&["Call", "CallMut"], trait_ref, head),
            _ => false,
        }
    }

    /// Whether an impl of one of the core traits `stronger` for the type takes
    /// arguments that this one does too.
    fn is_implied(&mut self, stronger: &[&str], trait_ref: TraitRef, head: Head) -> bool {
        let table = self.db.impl_table();
        for name in stronger {
            let Some(stronger) = self.db.core_def(name) else { continue };
            for &other in table.of_trait.get(&(stronger, head)).into_iter().flatten() {
                let Some(by) = self.db.impl_header(other).trait_ref else { continue };
                let mut overlap = Match::overlap(&mut self.db.types, self.def, other);
                if overlap.args(by.args, trait_ref.args) != Fit::No {
                    return true;
                }
            }
        }
        false
    }

    /// The facts of the trait's `where` hold for the type (spec 7.4.6).
    fn trait_where(&mut self, trait_ref: TraitRef) {
        let env = self.env();
        let subst = Subst::of_trait(trait_ref.def, trait_ref.args, self.self_ty);
        let generics = self.db.generics(trait_ref.def);
        for &fact in &generics.facts {
            if let Some(fact) = traits::false_fact(self.db, env, &subst, fact) {
                let owner = self.db.name_of(trait_ref.def);
                self.error(self.trait_span, TypeErrorKind::FactNotMet { owner, fact });
            }
        }
    }

    // ---------------------------------------------------------------------
    // Members

    /// Each member of the trait is here or has a default, and there is no
    /// other (spec 6.2.3).
    fn members(&mut self, trait_ref: TraitRef) {
        let mut missing: Vec<String> = Vec::new();
        for wanted in self.db.members(trait_ref.def) {
            let data = *self.db.def(wanted);
            let Some(name) = data.name else { continue };
            match self.db.member(self.def, name.name, data.kind) {
                Some(given) if data.kind == DefKind::Fn => self.method(trait_ref, wanted, given),
                Some(given) => self.constant(trait_ref, wanted, given),
                None if !self.db.has_default(wanted) => missing.push(self.db.name_of(wanted)),
                None => {}
            }
        }
        if !missing.is_empty() {
            let kind = TypeErrorKind::MissingItems {
                trait_name: self.db.name_of(trait_ref.def),
                names: missing.join("`, `"),
            };
            self.error(self.trait_span, kind);
        }
        for given in self.db.members(self.def) {
            let data = *self.db.def(given);
            let Some(name) = data.name else { continue };
            if self.db.member(trait_ref.def, name.name, data.kind).is_none() {
                let what = if data.kind == DefKind::Fn { "function" } else { "constant" };
                let (trait_name, name) = (self.db.name_of(trait_ref.def), self.db.name_of(given));
                self.error_at(given, TypeErrorKind::NotInTrait { trait_name, what, name });
            }
        }
    }

    fn differs(&mut self, trait_ref: TraitRef, given: DefId, how: String) {
        let kind = TypeErrorKind::MethodDiffers {
            name: self.db.name_of(given),
            trait_name: self.db.name_of(trait_ref.def),
            how,
        };
        self.error_at(given, kind);
    }

    /// Puts what the impl gives in place of the trait's parameters and those
    /// of its member `wanted`, when `given` has the same parameters.
    fn member_subst(&mut self, trait_ref: TraitRef, wanted: DefId, given: DefId) -> Option<Subst> {
        let own = self.db.identity_args(given);
        let subst = Subst::of_trait(trait_ref.def, trait_ref.args, self.self_ty).and(wanted, own);
        let (theirs, ours) = (self.db.generics(wanted), self.db.generics(given));
        if theirs.params.len() != ours.params.len() {
            let how = format!(
                "it has {} parameters known at compile time, and the trait's has {}",
                ours.params.len(),
                theirs.params.len(),
            );
            self.differs(trait_ref, given, how);
            return None;
        }
        let env = Some(given);
        for (their, our) in theirs.params.iter().zip(&ours.params) {
            let same = (their.position == our.position)
                && match (their.kind, our.kind) {
                    (ParamKind::Type(a), ParamKind::Type(b)) => {
                        let a = subst.bounds(self.db, env, a);
                        self.same_bounds(a, b)
                    }
                    (ParamKind::Value(a), ParamKind::Value(b)) => {
                        let a = subst.ty(self.db, env, a);
                        self.db.types.erase(a) == self.db.types.erase(b)
                    }
                    (ParamKind::Origin { outlives: a }, ParamKind::Origin { outlives: b }) => {
                        let same = Subst::apply_origin(&subst, self.db, env, a) == b;
                        same || (a.is_empty() && b.is_empty())
                    }
                    _ => false,
                };
            if !same {
                let name = self.db.text(our.name.name).to_string();
                let how = format!("its parameter `{name}` is not declared as in the trait");
                self.differs(trait_ref, given, how);
                return None;
            }
        }
        Some(subst)
    }

    /// Whether two bounds ask the same, in any order.
    fn same_bounds(&mut self, a: Bounds, b: Bounds) -> bool {
        let sorted = |db: &mut Db, bounds: Bounds| {
            let mut traits: Vec<TraitRef> = Vec::new();
            for index in 0..bounds.traits.len() {
                let mut trait_ref = db.types.trait_ref(db.types.at(bounds.traits, index));
                let args: Vec<Arg> = db.types.list(trait_ref.args).to_vec();
                let args: Vec<Arg> = args.into_iter().map(|arg| db.types.erase_arg(arg)).collect();
                trait_ref.args = db.types.list_of(&args);
                if !traits.contains(&trait_ref) {
                    traits.push(trait_ref);
                }
            }
            traits
        };
        let (theirs, ours) = (sorted(self.db, a), sorted(self.db, b));
        let same = (theirs.len() == ours.len()) && theirs.iter().all(|bound| ours.contains(bound));
        same && (a.outlives == b.outlives)
    }

    /// The method `given` has the signature of the trait's, `wanted` (spec
    /// 6.2.7, 10.13.1).
    fn method(&mut self, trait_ref: TraitRef, wanted: DefId, given: DefId) {
        let Some(subst) = self.member_subst(trait_ref, wanted, given) else { return };
        let (theirs, ours) = (self.db.signature(wanted), self.db.signature(given));
        if (theirs.marks.is_unsafe, theirs.marks.abi) != (ours.marks.is_unsafe, ours.marks.abi) {
            self.differs(
                trait_ref,
                given,
                "one is `unsafe` or `extern`, and the other is not".to_string(),
            );
        }
        if theirs.params.len() != ours.params.len() {
            let how = format!(
                "it has {} parameters, and the trait's has {}",
                ours.params.len(),
                theirs.params.len()
            );
            self.differs(trait_ref, given, how);
            return;
        }
        for (index, (&their, &our)) in theirs.params.iter().zip(&ours.params).enumerate() {
            let what = format!("parameter {}", index + 1);
            self.same_type(trait_ref, wanted, given, &subst, (their, our), &what);
        }
        self.same_type(trait_ref, wanted, given, &subst, (theirs.ret, ours.ret), "the result");
        self.same_opaques(trait_ref, wanted, given, &subst, (&theirs, &ours));
        self.no_more_facts(trait_ref, wanted, given, &subst);
    }

    /// The type of the trait's method as the impl's sees it, where each
    /// `some(...)` is the impl's own.
    fn as_given(&mut self, wanted: DefId, given: DefId, subst: &Subst, ty: TyId) -> TyId {
        let ty = subst.ty(self.db, Some(given), ty);
        let args = self.db.member_args(given);
        OwnOpaques {
            types: &mut self.db.types,
            from: wanted,
            to: given,
            args,
        }
        .fold_ty(ty)
    }

    fn same_type(
        &mut self,
        trait_ref: TraitRef,
        wanted: DefId,
        given: DefId,
        subst: &Subst,
        (their, our): (TyId, TyId),
        what: &str,
    ) {
        let their = self.as_given(wanted, given, subst, their);
        let error = [their, our].into_iter().any(|ty| self.db.types.has_error(Arg::Ty(ty)));
        if error || (their == our) {
            return;
        }
        let how = if self.db.types.erase(their) == self.db.types.erase(our) {
            format!("{what} does not have the origins it has in the trait")
        } else {
            format!(
                "{what} is `{}`, and `{}` in the trait",
                self.db.show(our),
                self.db.show(their)
            )
        };
        self.differs(trait_ref, given, how);
    }

    fn same_opaques(
        &mut self,
        trait_ref: TraitRef,
        wanted: DefId,
        given: DefId,
        subst: &Subst,
        (theirs, ours): (&Signature, &Signature),
    ) {
        for (&their, &our) in theirs.opaques.iter().zip(&ours.opaques) {
            let their = subst.bounds(self.db, Some(given), their);
            let args = self.db.member_args(given);
            let their = OwnOpaques {
                types: &mut self.db.types,
                from: wanted,
                to: given,
                args,
            }
            .fold_bounds(their);
            if !self.same_bounds(their, our) {
                let how = "its `some(...)` does not promise what the trait's does".to_string();
                self.differs(trait_ref, given, how);
            }
        }
    }

    /// The `where` of a method states nothing the trait's does not (spec
    /// 10.13.1).
    fn no_more_facts(&mut self, trait_ref: TraitRef, wanted: DefId, given: DefId, subst: &Subst) {
        let (theirs, ours) = (self.db.generics(wanted), self.db.generics(given));
        let known: Vec<Fact> = theirs.facts.iter().map(|&fact| self.fact(given, subst, fact)).collect();
        let own = Subst::default();
        for &fact in &ours.facts {
            let fact = self.fact(given, &own, fact);
            let is_known = known.iter().any(|&other| self.same_fact(other, fact));
            if !is_known {
                self.differs(
                    trait_ref,
                    given,
                    "its `where` asks for more than the trait's".to_string(),
                );
                return;
            }
        }
        if ours.preds.len() > theirs.preds.len() {
            self.differs(
                trait_ref,
                given,
                "its `where` asks for more than the trait's".to_string(),
            );
        }
    }

    fn same_fact(&mut self, a: Fact, b: Fact) -> bool {
        match (a, b) {
            (Fact::Bound { assoc: a, bounds: x }, Fact::Bound { assoc: b, bounds: y }) => {
                (a == b) && self.same_bounds(x, y)
            }
            (Fact::Equal { assoc: a, to: x }, Fact::Equal { assoc: b, to: y }) => (a, x) == (b, y),
            (Fact::Outlives { origin: a, outlived: x }, Fact::Outlives { origin: b, outlived: y }) => (a, x) == (b, y),
            _ => false,
        }
    }

    /// `fact` as `given` sees it. What an equation says of itself is not
    /// used to simplify it.
    fn fact(&mut self, given: DefId, subst: &Subst, fact: Fact) -> Fact {
        let outside = self.db.def(given).parent;
        match fact {
            Fact::Bound { assoc, bounds } => Fact::Bound {
                assoc: subst.ty(self.db, outside, assoc),
                bounds: subst.bounds(self.db, outside, bounds),
            },
            Fact::Equal { assoc, to } => Fact::Equal {
                assoc: subst.ty(self.db, outside, assoc),
                to: subst.ty(self.db, outside, to),
            },
            Fact::Outlives { origin, outlived } => Fact::Outlives {
                origin: subst.apply_origin(self.db, outside, origin),
                outlived: subst.apply_origin(self.db, outside, outlived),
            },
        }
    }

    /// The constant `given` is what the trait's, `wanted`, declares.
    fn constant(&mut self, trait_ref: TraitRef, wanted: DefId, given: DefId) {
        let Some(subst) = self.member_subst(trait_ref, wanted, given) else { return };
        let (their, our) = (self.db.const_item(wanted).kind, self.db.const_item(given).kind);
        match (their, our) {
            (ConstKind::Type { bounds, .. }, ConstKind::Type { value: Some(value), .. }) => {
                let bounds = subst.bounds(self.db, Some(given), bounds);
                if let Some(bound) = traits::unsatisfied(self.db, Some(given), bounds, value) {
                    let kind = TypeErrorKind::ValueBound {
                        ty: self.db.show(value),
                        bound,
                        name: self.db.name_of(given),
                    };
                    self.error_at(given, kind);
                } else if sized::lacks(self.db, Some(given), wanted, value) {
                    let (ty, name) = (self.db.show(value), self.db.name_of(given));
                    self.error_at(
                        given,
                        TypeErrorKind::ValueBound {
                            ty,
                            bound: traits::Unmet { bound: "Sized".to_string(), is_known: true },
                            name,
                        },
                    );
                }
            }
            (ConstKind::Type { .. }, ConstKind::Type { .. })
            | (ConstKind::Failed(_), _)
            | (_, ConstKind::Failed(_)) => {}
            (ConstKind::Value { ty: a, .. }, ConstKind::Value { ty: b, .. }) => {
                self.same_type(trait_ref, wanted, given, &subst, (a, b), "its type");
            }
            (ConstKind::Type { .. }, _) => self.differs(trait_ref, given, "the trait's is a type".to_string()),
            _ => self.differs(
                trait_ref,
                given,
                "the trait's is a value with a declared type".to_string(),
            ),
        }
    }

    // ---------------------------------------------------------------------
    // Copy, Bits, and Drop

    fn not_copy(&mut self, why: String) {
        let ty = self.db.show(self.self_ty);
        self.error(self.trait_span, TypeErrorKind::NotCopy { ty, why });
    }

    fn has_drop(&mut self, named: DefId) -> bool {
        let drop = self.db.core_def("Drop");
        drop.is_some_and(|drop| traits::impl_for(self.db, drop, named).is_some())
    }

    /// Spec 10.17.9. Its type is a declared one, as for every trait that only
    /// the owner of a type implements.
    fn bits(&mut self, head: Head) {
        let Head::Named(named) = head else { return };
        let Some(bits) = self.db.core_def("Bits") else { return };
        let env = self.env();
        let has_drop = self.has_drop(named);
        if has_drop || !kinds::may_be_bits(self.db, env, bits, self.self_ty) {
            let ty = self.db.show(self.self_ty);
            self.error(self.trait_span, TypeErrorKind::NotBits { ty });
        }
    }

    /// Spec 10.3.3.
    fn copy(&mut self, head: Head) {
        let Head::Named(named) = head else { return };
        let fields = self.db.fields(named);
        if self.db.def(named).kind == DefKind::ForeignType {
            self.not_copy("what it holds is not known".to_string());
        }
        if self.has_drop(named) {
            self.not_copy("it implements `Drop`".to_string());
        }
        let (Some(copy), TyKind::Named { args, .. }) = (self.db.core_def("Copy"), self.db.types.kind(self.self_ty))
        else {
            return;
        };
        let env = self.env();
        let tys = traits::field_tys(self.db, env, named, args);
        for (field, ty) in fields.fields.iter().zip(tys) {
            if !traits::implements(self.db, env, copy, ty) {
                let (name, ty) = (self.db.show_field(field.name), self.db.show(ty));
                self.not_copy(format!("its field `{name}` is `{ty}`, which is not"));
            }
        }
    }

    fn bad_drop(&mut self, why: String) {
        self.error(self.trait_span, TypeErrorKind::BadDrop { why });
    }

    /// Spec 10.5.4.
    fn drop(&mut self, head: Head) {
        let Head::Named(named) = head else { return };
        let fields = self.db.fields(named);
        let name = self.db.name_of(named);
        let is_right = match self.db.def(named).kind {
            DefKind::Struct => fields.backing.is_none(),
            DefKind::Union => !fields.raw,
            _ => false,
        };
        // An impl of `Copy` is where that conflict is reported.
        if !is_right {
            self.bad_drop("only a struct that is not packed, or a tagged union, has a destructor".to_string());
        } else if !self.has_bounds_of(named) {
            self.bad_drop(format!(
                "`{name}` has one for all of its arguments or for none, so the impl has exactly its parameters and bounds"
            ));
        }
    }

    /// Whether the impl asks of the parameters of its type exactly what the
    /// type does.
    fn has_bounds_of(&mut self, named: DefId) -> bool {
        let TyKind::Named { args, .. } = self.db.types.kind(self.self_ty) else { return false };
        let env = self.env();
        let subst = Subst::of(named, args);
        let (theirs, ours) = (self.db.generics(named), self.db.generics(self.def));
        for (index, their) in theirs.params.iter().enumerate() {
            let arg = self.db.types.at(args, index);
            // An origin that is left out is one of its own.
            let own = as_param(&self.db.types, arg);
            let our = own
                .and_then(|own| ours.params.get(own.index as usize))
                .map(|our| our.kind);
            let same = match (their.kind, our) {
                (ParamKind::Type(their), Some(ParamKind::Type(our))) => {
                    let their = subst.bounds(self.db, env, their);
                    self.same_bounds(their, our)
                }
                (ParamKind::Value(_), Some(ParamKind::Value(_))) => true,
                (ParamKind::Origin { outlives: their }, our) => {
                    let their = subst.apply_origin(self.db, env, their);
                    let our = match our {
                        Some(ParamKind::Origin { outlives }) => outlives,
                        _ => List::EMPTY,
                    };
                    their == our
                }
                _ => false,
            };
            if !same {
                return false;
            }
        }
        let known: Vec<Fact> = theirs
            .facts
            .iter()
            .map(|&fact| self.fact(self.def, &subst, fact))
            .collect();
        let none = Subst::default();
        let own: Vec<Fact> = ours
            .facts
            .iter()
            .map(|&fact| self.fact(self.def, &none, fact))
            .collect();
        let all_in = |check: &mut Self, some: &[Fact], others: &[Fact]| {
            some.iter()
                .all(|&fact| others.iter().any(|&other| check.same_fact(fact, other)))
        };
        all_in(self, &known, &own) && all_in(self, &own, &known) && (theirs.preds.len() == ours.preds.len())
    }
}

/// The parameter that `arg` is, when it is one alone.
fn as_param(types: &Types, arg: Arg) -> Option<GenericId> {
    match arg {
        Arg::Ty(ty) => match types.kind(ty) {
            TyKind::Param(param) => Some(param),
            _ => None,
        },
        Arg::Value(value) => types.value(value).as_param(),
        Arg::Origin(origin) => match types.list(origin) {
            [OriginPart::Generic(param)] => Some(*param),
            _ => None,
        },
    }
}

/// Adds the parameters that matching `arg` gives a value: those in it, but for
/// what is only computed from (spec 6.2.2).
fn params_given(types: &Types, arg: Arg, out: &mut Vec<GenericId>) {
    out.extend(as_param(types, arg));
    let Arg::Ty(ty) = arg else { return };
    match types.kind(ty) {
        TyKind::Assoc { .. } | TyKind::Call { .. } => {}
        kind => types.each_part(kind, &mut |part| params_given(types, part, out)),
    }
}

/// Whether `'static` is in a part of `arg` that a selection would compare.
fn holds_static(types: &Types, arg: Arg) -> bool {
    match arg {
        Arg::Ty(ty) => {
            let mut found = false;
            types.each_part(types.kind(ty), &mut |part| found = found || holds_static(types, part));
            found
        }
        Arg::Value(_) => false,
        Arg::Origin(origin) => origin == types.statics,
    }
}

/// Makes each opaque type of the function `from` the one of `to` at the same
/// index.
struct OwnOpaques<'t> {
    types: &'t mut Types,
    from: DefId,
    to: DefId,
    args: List<Arg>,
}

impl Fold for OwnOpaques<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        let kind = match self.types.kind(ty) {
            TyKind::Opaque { def, index, .. } if def == self.from => {
                TyKind::Opaque { def: self.to, index, args: self.args }
            }
            kind => fold_kind(self, kind),
        };
        self.types.intern(kind)
    }

    fn fold_value(&mut self, value: ValueId) -> ValueId {
        value
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        origin
    }
}
