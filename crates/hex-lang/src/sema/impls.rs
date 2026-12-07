//! The impl table and the checks on each impl.
//!
//! The table files each impl under its trait and its head, the constructor
//! of the impl's type: `List` in `impl<T> Show for List(T)`, `?` in
//! `impl<T> Try for ?T`. Finding the impls for a type is one lookup, and
//! matching one binds each impl parameter to the matching part of the type.
//!
//! Coherence: two impls of a trait for one head must differ in the
//! constructor of some trait argument, as `Mul(f32)` and `Mul(Vec2)` do.
//! An argument written as an impl parameter matches every constructor, so
//! it conflicts with any other impl that matches elsewhere.
//!
//! `check_impl` reports what is wrong with one impl: it is in the wrong
//! package, it conflicts with another impl or with a trait the compiler
//! implements itself, it implements `Copy`, its members do not match its
//! trait, or its type does not implement a trait its trait requires.

use std::{collections::HashMap, rc::Rc};

use super::{
    display,
    errors::SemaErrorKind,
    items,
    subst::Subst,
    tables::auto,
    traits::{self, Answer},
    ty::{Arg, GenericId, PolyId, Prim, TraitRef, TyId, TyKind, Types},
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind},
    source::FileId,
    syntax::{ast::ItemKind, span::Span},
};

/// The constructor of a type, which impls are filed under.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Head {
    Prim(Prim),
    Ref {
        mutable: bool,
    },
    Raw,
    Optional,
    Array,
    Slice,
    /// `any`: an impl for the bare `any` covers every `any(..)` type, so
    /// its methods can be called on any trait object.
    Any,
    /// A declared struct, union or enum.
    Named(DefId),
}

/// The head of `ty`, or `None` for types no impl can be written for, such
/// as function types and anonymous structs.
pub fn head_of(types: &Types, ty: TyId) -> Option<Head> {
    Some(match types.kind(ty) {
        TyKind::Prim(prim) => Head::Prim(prim),
        TyKind::Ref { mutable, .. } => Head::Ref { mutable },
        TyKind::Raw(_) => Head::Raw,
        TyKind::Optional(_) => Head::Optional,
        TyKind::Array(..) => Head::Array,
        TyKind::Slice(_) => Head::Slice,
        TyKind::Any(_) => Head::Any,
        TyKind::Named { def, .. } => Head::Named(def),
        _ => return None,
    })
}

/// Every impl in the compilation, filed by head.
#[derive(Debug, Default)]
pub struct ImplTable {
    /// The impls of each trait for each head, in source order, packages in
    /// the order they were added. When two conflict, `check_impl` reports
    /// the later one.
    trait_impls: HashMap<(DefId, Head), Vec<DefId>>,
    /// The impls of every trait for each head, in source order.
    trait_impls_of: HashMap<Head, Vec<DefId>>,
    /// Inherent impls, `impl T { ... }`. A type may have several.
    inherent: HashMap<Head, Vec<DefId>>,
}

impl ImplTable {
    /// The impls of `trait_def` for types with this head.
    pub fn trait_impls(&self, trait_def: DefId, head: Head) -> &[DefId] {
        self.trait_impls.get(&(trait_def, head)).map_or(&[], |impls| impls)
    }

    /// The impls of any trait for types with this head, in source order.
    pub fn trait_impls_of(&self, head: Head) -> &[DefId] {
        self.trait_impls_of.get(&head).map_or(&[], |impls| impls)
    }

    /// The inherent impls for types with this head, in source order.
    pub fn inherent(&self, head: Head) -> &[DefId] {
        self.inherent.get(&head).map_or(&[], |impls| impls)
    }
}

/// Builds the table from every impl in every package. Impls whose header
/// has an error are left out; the error was already reported.
pub fn impl_table(db: &mut Db, (): ()) -> Rc<ImplTable> {
    let mut table = ImplTable::default();
    let packages: Vec<_> = db.packages().collect();
    for package in packages {
        let items = db.package_items(package);
        for &def in &items.defs {
            if db.def(def).kind != DefKind::Impl || !is_well_formed(db, def) {
                continue;
            }
            let header = db.impl_header(def);
            let head = head_of(&db.types, header.self_ty).expect("a well-formed impl has a head");
            match header.trait_ref {
                Some(trait_ref) => {
                    table.trait_impls.entry((trait_ref.def, head)).or_default().push(def);
                    table.trait_impls_of.entry(head).or_default().push(def);
                }
                None => table.inherent.entry(head).or_default().push(def),
            }
        }
    }
    Rc::new(table)
}

/// Whether the impl's header lowered without errors and follows the
/// coherence rule, so it can be filed and matched.
fn is_well_formed(db: &mut Db, impl_def: DefId) -> bool {
    let header = db.impl_header(impl_def);
    if header.self_ty == TyId::ERROR || (!header.inherent && header.trait_ref.is_none()) {
        return false;
    }
    let param_count = db.generics(impl_def).params.len();
    items::head_is_simple(db, impl_def, header.self_ty, param_count)
}

/// Matches `ty` against the impl's type, giving each impl parameter its
/// part of `ty`: matching `&int` against `impl<T> ... for &T` gives
/// `T := int`. `None` if `ty` does not have the impl's shape.
pub fn match_head(db: &mut Db, impl_def: DefId, ty: TyId) -> Option<Subst> {
    let pattern = db.impl_header(impl_def).self_ty;
    // Each pair is a part of the impl's type, which must be one of its
    // parameters, and the matching part of `ty`.
    let pairs: Vec<(Arg, Arg)> = match (db.types.kind(pattern), db.types.kind(ty)) {
        (TyKind::Prim(a), TyKind::Prim(b)) if a == b => Vec::new(),
        (TyKind::Ref { mutable: m1, to: p }, TyKind::Ref { mutable: m2, to: t }) if m1 == m2 => {
            vec![(Arg::Ty(p), Arg::Ty(t))]
        }
        (TyKind::Raw(p), TyKind::Raw(t))
        | (TyKind::Optional(p), TyKind::Optional(t))
        | (TyKind::Slice(p), TyKind::Slice(t)) => vec![(Arg::Ty(p), Arg::Ty(t))],
        (TyKind::Array(p, p_len), TyKind::Array(t, t_len)) => {
            vec![(Arg::Ty(p), Arg::Ty(t)), (Arg::Value(p_len), Arg::Value(t_len))]
        }
        (TyKind::Any(pattern_traits), TyKind::Any(_)) if pattern_traits.is_empty() => Vec::new(),
        (TyKind::Named { def: d1, args: pattern_args }, TyKind::Named { def: d2, args }) if d1 == d2 => {
            let (pattern_args, args) = (db.types.list(pattern_args), db.types.list(args));
            pattern_args.iter().copied().zip(args.iter().copied()).collect()
        }
        _ => return None,
    };
    let mut subst = Subst::new();
    for (pattern, arg) in pairs {
        let param = match (pattern, arg) {
            (Arg::Ty(p), Arg::Ty(_)) => match db.types.kind(p) {
                TyKind::Param(param) => param,
                _ => return None,
            },
            (Arg::Value(p), Arg::Value(_)) => db.types.poly(p).as_param()?,
            _ => return None,
        };
        subst.insert(param, arg);
    }
    Some(subst)
}

// -------------------------------------------------------------------------
// Checks

/// Every problem with the impl `impl_def` that its header query does not
/// already report. Asked once, when diagnostics are collected.
pub fn check_impl(db: &mut Db, impl_def: DefId) -> Vec<Diagnostic> {
    let mut check = Check::new(db, impl_def);
    if is_well_formed(check.db, impl_def) {
        check.placement();
    }
    check.out
}

/// The state of checking one impl: where it is, and what was found.
struct Check<'db> {
    db: &'db mut Db,
    impl_def: DefId,
    file: FileId,
    /// The spans of the impl's type and, for a trait impl, its trait.
    self_span: Span,
    trait_span: Span,
    out: Vec<Diagnostic>,
}

impl<'db> Check<'db> {
    fn new(db: &'db mut Db, impl_def: DefId) -> Check<'db> {
        let data = db.def(impl_def).clone();
        let parsed = db.file_ast(data.file);
        let item = &parsed.ast[data.item.expect("impls are items")];
        let ItemKind::Impl(decl) = &item.kind else { unreachable!("check_impl is asked only for impls") };
        let self_span = parsed.ast[decl.self_ty].span;
        let trait_span = decl.trait_ref.map_or(self_span, |t| parsed.ast[t].span);
        Check {
            db,
            impl_def,
            file: data.file,
            self_span,
            trait_span,
            out: Vec::new(),
        }
    }

    fn error(&mut self, span: Span, kind: SemaErrorKind) {
        self.out.push(Diagnostic::sema(self.file, span, kind));
    }

    /// Checks that the impl may exist at all, then its members. Each check
    /// stops at its first error, since later ones would repeat it.
    fn placement(&mut self) {
        let header = self.db.impl_header(self.impl_def);
        let head = head_of(&self.db.types, header.self_ty).expect("a well-formed impl has a head");
        if !self.in_right_package(head, header.trait_ref.map(|t| t.def)) {
            self.error(self.self_span, SemaErrorKind::OrphanImpl);
            return;
        }
        let Some(trait_ref) = header.trait_ref else { return };
        let trait_name = self.db.core_name(trait_ref.def).map(str::to_string);
        if trait_name.as_deref() == Some("Copy") {
            self.error(self.trait_span, SemaErrorKind::CopyImpl);
            return;
        }
        let builtin = trait_name.is_some_and(|name| implemented_by_compiler(self.db, &name, head));
        if builtin || self.conflicts_with_earlier(trait_ref.def, head) {
            let trait_name = display::show_trait(self.db, trait_ref);
            let ty = display::show(self.db, header.self_ty);
            self.error(self.self_span, SemaErrorKind::ConflictingImpl { trait_name, ty });
            return;
        }
        self.members(trait_ref.def);
        self.supertraits(trait_ref, header.self_ty);
    }

    /// Checks that the type implements every trait the implemented trait
    /// requires: `impl Shape for Square` needs `Square` to implement
    /// `Named` when `Shape` is `type(Named)`.
    fn supertraits(&mut self, trait_ref: TraitRef, self_ty: TyId) {
        for sup in traits::supertraits(self.db, trait_ref, self_ty) {
            if traits::solve(self.db, sup.def, sup.args, self_ty) == Answer::No {
                let ty = display::show(self.db, self_ty);
                let (bound, trait_name) = (
                    display::show_trait(self.db, sup),
                    display::show_trait(self.db, trait_ref),
                );
                self.error(
                    self.self_span,
                    SemaErrorKind::MissingSuperImpl { ty, bound, trait_name },
                );
            }
        }
    }

    /// Whether an earlier impl of the trait for the same head matches every
    /// trait argument this one does.
    fn conflicts_with_earlier(&mut self, trait_def: DefId, head: Head) -> bool {
        let table = self.db.impl_table();
        let impls = table.trait_impls(trait_def, head);
        let position = impls
            .iter()
            .position(|&i| i == self.impl_def)
            .expect("a well-formed impl is in the table");
        let mine = arg_keys(self.db, self.impl_def);
        impls[..position].iter().any(|&earlier| {
            let theirs = arg_keys(self.db, earlier);
            mine.iter().zip(theirs.iter()).all(|(a, b)| a.overlaps(b))
        })
    }

    /// The orphan rule: an impl must be in the package that declares the
    /// trait or the type. Inherent impls of types that are not declared
    /// anywhere, such as `impl str`, can only be in `core`.
    fn in_right_package(&self, head: Head, trait_def: Option<DefId>) -> bool {
        let package = self.db.def(self.impl_def).package;
        let type_is_local = matches!(head, Head::Named(def) if self.db.def(def).package == package);
        match trait_def {
            Some(trait_def) => type_is_local || (self.db.def(trait_def).package == package),
            None => type_is_local || (package == self.db.core_package()),
        }
    }

    /// Checks the impl's members against its trait: each member must be in
    /// the trait with a matching signature, and each trait member without a
    /// default must be in the impl.
    fn members(&mut self, trait_def: DefId) {
        let header = self.db.impl_header(self.impl_def);
        let trait_ref = header.trait_ref.expect("only trait impls have their members checked");
        // The trait's `Self` and parameters, as this impl gives them.
        let mut subst = Subst::new();
        subst.insert(
            GenericId { owner: trait_def, index: GenericId::SELF },
            Arg::Ty(header.self_ty),
        );
        for (index, &arg) in self.db.types.list(trait_ref.args).iter().enumerate() {
            subst.insert(GenericId { owner: trait_def, index: index as u32 }, arg);
        }
        let trait_members = items::children(self.db, trait_def);
        let impl_members = items::children(self.db, self.impl_def);
        for &member in &impl_members {
            let data = self.db.def(member).clone();
            let name = data.name.expect("impl members are named");
            match items::child_named(self.db, trait_def, name, data.kind) {
                Some(in_trait) if data.kind == DefKind::Fn => {
                    if let Some(kind) = compare_method(self.db, in_trait, member, &subst) {
                        self.error(data.name_span, kind);
                    }
                }
                Some(_) => {}
                None => {
                    let name = self.db.name(name).to_string();
                    let trait_name = display::show_trait(self.db, trait_ref);
                    self.error(data.name_span, SemaErrorKind::NotATraitMember { name, trait_name });
                }
            }
        }
        for &member in &trait_members {
            let data = self.db.def(member).clone();
            let name = data.name.expect("trait members are named");
            let implemented = impl_members
                .iter()
                .any(|&m| (self.db.def(m).name == Some(name)) && (self.db.def(m).kind == data.kind));
            if !implemented && !has_default(self.db, member) {
                let name = self.db.name(name).to_string();
                self.error(self.trait_span, SemaErrorKind::MissingMember { name });
            }
        }
    }
}

/// What tells one impl's trait argument apart from another's.
#[derive(Clone, Debug, PartialEq, Eq)]
enum ArgKey {
    /// An impl parameter, which matches any argument.
    Any,
    /// A type with a constructor.
    Head(Head),
    /// A type with no constructor, such as an array, compared whole.
    Other(TyId),
    /// A value, such as the `8` in `Grid(8)`.
    Value(PolyId),
}

impl ArgKey {
    /// Whether some argument could match both keys.
    fn overlaps(&self, other: &ArgKey) -> bool {
        match (self, other) {
            (ArgKey::Any, _) | (_, ArgKey::Any) => true,
            _ => self == other,
        }
    }
}

/// The keys of a trait impl's arguments, in order.
fn arg_keys(db: &mut Db, impl_def: DefId) -> Vec<ArgKey> {
    let header = db.impl_header(impl_def);
    let Some(trait_ref) = header.trait_ref else { return Vec::new() };
    let types = &db.types;
    types
        .list(trait_ref.args)
        .iter()
        .map(|&arg| match arg {
            Arg::Ty(ty) => match types.kind(ty) {
                TyKind::Param(_) | TyKind::Error => ArgKey::Any,
                _ => match head_of(types, ty) {
                    Some(head) => ArgKey::Head(head),
                    None => ArgKey::Other(ty),
                },
            },
            Arg::Value(value) => match types.poly(value).as_param() {
                Some(_) => ArgKey::Any,
                None => ArgKey::Value(value),
            },
        })
        .collect()
}

/// Whether the compiler already implements the core trait `name` for every
/// type with this head, so a written impl would conflict.
fn implemented_by_compiler(db: &Db, name: &str, head: Head) -> bool {
    let shape = match head {
        Head::Prim(prim) => return auto::prim_impl(name, prim).is_some(),
        Head::Optional => auto::Shape::Optional,
        Head::Array => auto::Shape::Array,
        Head::Slice => auto::Shape::Slice,
        Head::Raw => auto::Shape::Raw,
        Head::Named(def) if db.def(def).kind == DefKind::Enum => auto::Shape::Enum,
        Head::Named(_) | Head::Ref { .. } | Head::Any => return false,
    };
    auto::shape_implements(name, shape)
}

/// Whether a trait member has a default: a method with a body, or an
/// associated `const` with a value.
fn has_default(db: &mut Db, member: DefId) -> bool {
    let data = db.def(member).clone();
    let parsed = db.file_ast(data.file);
    match &parsed.ast[data.item.expect("trait members are items")].kind {
        ItemKind::Fn(decl) => decl.body.is_some(),
        ItemKind::Const(decl) => decl.value.is_some(),
        _ => false,
    }
}

/// Compares an impl's method with the trait's, after giving the trait's
/// `Self` and parameters their values in `subst`. The trait method's own
/// generic parameters stand for the impl method's, in order. Returns the
/// error to report, if any.
fn compare_method(db: &mut Db, trait_method: DefId, impl_method: DefId, subst: &Subst) -> Option<SemaErrorKind> {
    let name = db
        .name(db.def(impl_method).name.expect("methods are named"))
        .to_string();
    let trait_generics = db.generics(trait_method);
    let impl_generics = db.generics(impl_method);
    if trait_generics.params.len() != impl_generics.params.len() {
        return Some(SemaErrorKind::MethodGenericsMismatch { name });
    }
    let mut subst = subst.clone();
    for (index, arg) in items::own_args(db, impl_method).into_iter().enumerate() {
        subst.insert(GenericId { owner: trait_method, index: index as u32 }, arg);
    }
    for (expected, found) in trait_generics.params.iter().zip(impl_generics.params.iter()) {
        // The trait's parameter types, bounds included, with the trait's
        // parameters replaced by the impl's.
        let same = subst.ty(db, expected.ty) == found.ty;
        if !same {
            return Some(SemaErrorKind::MethodGenericsMismatch { name });
        }
    }
    let trait_sig = db.fn_sig(trait_method);
    let impl_sig = db.fn_sig(impl_method);
    let params: Vec<TyId> = trait_sig.params.iter().map(|&p| subst.ty(db, p)).collect();
    let params = db.types.intern_list(&params);
    let ret = subst.ty(db, trait_sig.ret);
    let expected = db.types.intern(TyKind::Fn { params, ret });
    let impl_params = db.types.intern_list(&impl_sig.params);
    let found = db.types.intern(TyKind::Fn { params: impl_params, ret: impl_sig.ret });
    // Either signature may hold an error that was already reported.
    if (expected == found) || db.types.contains_error(expected) || db.types.contains_error(found) {
        return None;
    }
    let expected = display::show(db, expected);
    let found = display::show(db, found);
    Some(SemaErrorKind::MethodMismatch { name, expected, found })
}
