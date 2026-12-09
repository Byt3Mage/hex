//! Instances: a function, constant, or closure together with the
//! values of its generic parameters. MIR is monomorphic, so every body,
//! every direct call and every use of a generic constant names an
//! instance, interned as an `InstanceId`.
//!
//! The arguments are listed in one fixed order, so the same instance is
//! always interned as the same id:
//!
//! 1. the arguments of the enclosing impl or trait, when the item is
//!    declared inside one;
//! 2. `Self`, when that enclosing item is a trait;
//! 3. the item's own arguments, from its `<...>`.
//!
//! A closure has no generic parameters of its own; its arguments are those
//! of the function that holds it, in the same order, and so are those of
//! an expression computed at compile time on its own (`ComptimeExpr`). A
//! glue body (see `glue`) has no arguments: its type says everything.
//!
//! An instance lowers from its item's checked body (`typed`): the body
//! checked once for every instance, or a copy checked for the instance
//! when the body has compile-time code that depends on its arguments.
//! Before it is lowered, `check` makes sure it can be.

use crate::fx::HashMap;
use std::rc::Rc;

use super::glue::{self, Glue};
use crate::{
    comptime::{ConstError, errors::ComptimeErrorKind, statics::StaticId},
    db::Db,
    diagnostics::{Diagnostic, Reported},
    resolve::{DefId, DefKind, LocalId},
    sema::{
        display::{self, def_name},
        intern::Interner,
        predicates,
        subst::Subst,
        thir::{TExprKind, Thir},
        ty::{Arg, ClosureId, List, NotConcrete, TyId, TyKind},
    },
    source::FileId,
    syntax::{ast::ExprId, span::Span},
};

/// What an instance instantiates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Item {
    /// A function or constant.
    Def(DefId),
    /// A closure expression.
    Closure(ClosureId),
    /// A body the compiler writes itself, for an operation on the type.
    Glue(Glue, TyId),
    /// An expression computed at compile time on its own, such as a
    /// comptime argument, a `where` predicate or a `comptime` expression in
    /// a body. Its arguments are those of the definition that holds it.
    Comptime(ComptimeExpr),
}

/// An expression of the body of `owner`, computed at compile time: as a
/// value of type `ty` when given, and of its own type otherwise. `env`
/// gives what the body's locals hold for it: the items of the `comptime
/// for` loops around it, and the types of the locals named inside
/// `@typeof` in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ComptimeExpr {
    pub owner: DefId,
    pub expr: ExprId,
    pub ty: Option<TyId>,
    pub env: EnvId,
    /// What of `expr` is computed: all of it, or for a `comptime match`,
    /// which arm it takes or a binding of that arm.
    pub part: Part,
}

/// What a `ComptimeExpr` computes of its expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Part {
    /// The expression's value.
    Whole,
    /// The position of the arm a `comptime match` takes, as an `int`.
    Arm,
    /// The value `local` holds in arm `arm` of a `comptime match`, the arm
    /// it takes.
    Binding { arm: u32, local: crate::resolve::LocalId },
}

/// Expressions computed on their own are few and scattered, so their
/// query results are hashed.
impl crate::query::Key for ComptimeExpr {}

/// An interned environment of a `ComptimeExpr`: a list of locals with what
/// each holds, sorted by local.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EnvId(usize);

impl EnvId {
    /// The environment that gives no local anything.
    pub const EMPTY: EnvId = EnvId(0);
}

/// What one local holds for an expression computed on its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EnvValue {
    /// The item of an unrolled `comptime for`: its value.
    Item(StaticId),
    /// A local named inside `@typeof`: only its type, since nothing reads
    /// it.
    Type(TyId),
}

/// Every environment of the compilation, each stored once.
pub struct Envs {
    list: Vec<Rc<[(LocalId, EnvValue)]>>,
    ids: HashMap<Rc<[(LocalId, EnvValue)]>, EnvId>,
}

impl Default for Envs {
    /// The environments with only the empty one, `EnvId::EMPTY`.
    fn default() -> Envs {
        let empty: Rc<[(LocalId, EnvValue)]> = Rc::from([]);
        Envs {
            list: vec![empty.clone()],
            ids: HashMap::from_iter([(empty, EnvId::EMPTY)]),
        }
    }
}

impl Envs {
    /// The id of the environment holding `entries`, in any order, adding
    /// it on first use.
    pub fn intern(&mut self, mut entries: Vec<(LocalId, EnvValue)>) -> EnvId {
        entries.sort();
        entries.dedup();
        let entries: Rc<[(LocalId, EnvValue)]> = entries.into();
        if let Some(&id) = self.ids.get(&entries) {
            return id;
        }
        let id = EnvId(self.list.len());
        self.list.push(entries.clone());
        self.ids.insert(entries, id);
        id
    }

    pub fn get(&self, id: EnvId) -> Rc<[(LocalId, EnvValue)]> {
        self.list[id.0].clone()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Instance {
    pub item: Item,
    /// Every generic argument, in the order the module doc gives. All are
    /// concrete: no generic parameter, inference variable, comptime term
    /// not computed yet, or error type is left (`Types::is_concrete`). An
    /// `Item::Comptime` that depends on no generic parameter (`is_closed`)
    /// has none at all, so it is one instance whoever computes it.
    pub args: List<Arg>,
    /// Only `Instance::new` makes an instance, so every one keeps the rule
    /// above.
    _checked: Checked,
}

/// The proof that an instance was made by `Instance::new`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Checked;

impl Instance {
    /// `item` with `args`, when they are concrete; the reason they are not
    /// otherwise. A glue body takes no arguments, and its type must be
    /// concrete instead. Every other item takes one argument per generic
    /// parameter of its owner, in the order of the module doc: the checker
    /// and the resolver build each list that way, so a list of another
    /// length is a compiler bug, kept with the database as an internal
    /// error, and the instance is refused as erroneous.
    pub fn new(db: &mut Db, item: Item, args: List<Arg>) -> Result<Instance, NotConcrete> {
        let args = match item {
            Item::Comptime(key) if is_closed(db, key) => List::EMPTY,
            Item::Glue(_, ty) => match (db.types.is_concrete(ty), Reported::carried(&db.types, ty)) {
                (true, _) => List::EMPTY,
                (false, Some(reported)) => return Err(NotConcrete::Erroneous(reported)),
                (false, None) => return Err(NotConcrete::Open),
            },
            _ => args,
        };
        let owner = match item {
            Item::Def(def) => Some(def),
            Item::Closure(closure) => Some(closure.owner),
            Item::Comptime(key) if !args.is_empty() => Some(key.owner),
            Item::Comptime(_) | Item::Glue(..) => None,
        };
        if let Some(owner) = owner
            && (instance_params(db, owner).len() != args.len())
        {
            let at = item_at(db, item);
            let what = "an instance is made with a different number of arguments than its definition has parameters";
            return Err(NotConcrete::Erroneous(
                db.internal_error(Diagnostic::internal(at, what)),
            ));
        }
        db.types.concrete(args)?;
        Ok(Instance { item, args, _checked: Checked })
    }

    /// The definition `def`, which has no generic parameters, with no
    /// arguments. No arguments are always concrete.
    pub fn plain(def: DefId) -> Instance {
        Instance {
            item: Item::Def(def),
            args: List::EMPTY,
            _checked: Checked,
        }
    }

    /// Whether the instance depends on types it was made for: it has
    /// generic arguments, or it is glue, whose type is its argument. The
    /// uses of such an instance belong to the chain of generic instances
    /// that made it (`mono`).
    pub fn is_generic(&self) -> bool {
        !self.args.is_empty() || matches!(self.item, Item::Glue(..))
    }

    /// The instance whose checked body holds this one's: for a closure,
    /// the function that holds it with the same arguments, which are
    /// concrete since the closure's are; the instance itself otherwise.
    pub fn holder(&self) -> Instance {
        match self.item {
            Item::Closure(closure) => Instance { item: Item::Def(closure.owner), ..*self },
            _ => *self,
        }
    }

    /// The definition whose generic parameters `args` gives values to:
    /// the item itself, the function that holds a closure, or the
    /// definition that holds an expression computed at compile time. Glue
    /// has none.
    pub fn owner(&self) -> Option<DefId> {
        match self.item {
            Item::Def(def) => Some(def),
            Item::Closure(closure) => Some(closure.owner),
            Item::Comptime(key) => Some(key.owner),
            Item::Glue(..) => None,
        }
    }
}

/// Whether the expression computed at compile time `key` depends on no
/// generic parameter of the definition that holds it: nothing in its
/// checked tree mentions one, nor does its value's type, and it names no
/// associated constant of that definition's impl or trait, whose value
/// each instance chooses. Such an expression has one value for every
/// instance.
pub fn is_closed(db: &mut Db, key: ComptimeExpr) -> bool {
    let typed = db.typed_comptime(key);
    if typed.mentions_params(&db.types) || typed.value_ty.is_some_and(|ty| db.types.mentions_params(ty)) {
        return false;
    }
    !typed
        .exprs
        .iter()
        .any(|expr| matches!(expr.kind, TExprKind::Const(def) if generic_parent(db, def).is_some()))
}

/// An interned instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct InstanceId(u32);

crate::idx!(InstanceId);
crate::dense_key!(InstanceId);

/// Every instance of the compilation, each stored once.
#[derive(Default)]
pub struct Instances {
    interner: Interner<Instance>,
}

impl Instances {
    /// The id of `instance`, adding it on first use.
    pub fn intern(&mut self, instance: Instance) -> InstanceId {
        InstanceId(self.interner.intern(instance))
    }

    pub fn get(&self, id: InstanceId) -> Instance {
        *self.interner.get(id.0)
    }
}

pub use crate::sema::items::{generic_parent, instance_params};

/// The substitution that turns the instance's declaration into the
/// instance: each generic parameter of the owner, its parent and the
/// parent's `Self`, mapped to its argument. A closed expression computed
/// at compile time (`is_closed`) has no arguments, and needs none.
pub fn subst(db: &mut Db, instance: &Instance) -> Subst {
    match (instance.owner(), instance.item) {
        (None, _) => Subst::new(),
        (Some(_), Item::Comptime(_)) if instance.args.is_empty() => Subst::new(),
        (Some(owner), _) => params_subst(db, owner, instance.args),
    }
}

/// The substitution that gives the generic parameters of `owner`, its
/// parent and the parent's `Self` the arguments `args`, in instance order,
/// concrete or not.
pub fn params_subst(db: &mut Db, owner: DefId, args: List<Arg>) -> Subst {
    let params = instance_params(db, owner);
    // An instance has exactly one argument per generic parameter.
    if params.len() != args.len() {
        let at = Some((db.def(owner).file, db.def(owner).name_span));
        let what = "an instance has a different number of arguments than its definition has parameters";
        let _ = db.internal_error(Diagnostic::internal(at, what));
    }
    let mut subst = Subst::new();
    for (param, &arg) in params.into_iter().zip(db.types.list(args).iter()) {
        subst.insert(param, arg);
    }
    subst.for_owner(owner)
}

/// The parameter types and return type of the instance's body. A
/// constant's body takes nothing and returns its value. A closure's
/// body takes a reference to the closure value first, which is how it
/// reaches its captured values, then the closure's own parameters; this
/// matches `Call::call(f: &Self, ...)`.
pub fn signature(db: &mut Db, id: InstanceId) -> (Box<[TyId]>, TyId) {
    let instance = db.instances.get(id);
    let subst = subst(db, &instance);
    match instance.item {
        // A constant's body computes its value from nothing.
        // An instance is made of a constant only once its type is known:
        // a constant without one is an error where it is declared, and
        // nothing that names it is lowered (`lower::mir_body`). Without a
        // type, the value has the error type, carrying an internal error.
        Item::Def(def) if db.def(def).kind == DefKind::Const => match db.const_type(def) {
            Some(ty) => (Box::new([]), subst.ty(db, ty)),
            None => {
                let at = Some((db.def(def).file, db.def(def).name_span));
                let what = "an instance is made of a constant without a type";
                let reported = db.internal_error(Diagnostic::internal(at, what));
                (Box::new([]), db.types.error(reported))
            }
        },
        Item::Def(def) => {
            let sig = db.fn_sig(def);
            let params = sig.params.iter().map(|&param| subst.ty(db, param)).collect();
            (params, subst.ty(db, sig.ret))
        }
        Item::Closure(closure) => {
            let owner = db.instances.intern(instance.holder());
            let declared = typed(db, owner)
                .closures
                .get(closure.index as usize)
                .map(|closure| closure.ty);
            let found = declared.and_then(|declared| {
                let ty = subst.ty(db, declared);
                closure_signature(db, ty)
            });
            match found {
                Some(signature) => signature,
                // An instance is made of a closure only from its type, which
                // names a closure of the tree of the function that holds it,
                // and that closure's node has that closure type.
                None => {
                    let at = item_at(db, instance.item);
                    let what = "a closure instance names no closure of its tree";
                    let reported = db.internal_error(Diagnostic::internal(at, what));
                    (Box::new([]), db.types.error(reported))
                }
            }
        }
        Item::Glue(glue, ty) => glue::signature(db, glue, ty),
        Item::Comptime(key) => {
            let ty = match key.ty.or_else(|| db.typed_comptime(key).value_ty) {
                Some(ty) => ty,
                // An expression checked on its own always has a value.
                None => {
                    let file = db.def(key.owner).file;
                    let span = db.file_ast(file).ast[key.expr].span;
                    let what = "an expression computed on its own has no type";
                    let reported = db.internal_error(Diagnostic::internal(Some((file, span)), what));
                    db.types.error(reported)
                }
            };
            (Box::new([]), subst.ty(db, ty))
        }
    }
}

/// The parameter types and return type of the body of a closure of type
/// `ty`: a reference to the closure value, then the closure's own
/// parameters, as `Call::call(f: &Self, ...)` takes them. `None` when `ty`
/// is not a closure type.
pub fn closure_signature(db: &mut Db, ty: TyId) -> Option<(Box<[TyId]>, TyId)> {
    let TyKind::Closure { params, ret, .. } = db.types.kind(ty) else { return None };
    let env = db.types.intern(TyKind::Ref { mutable: false, to: ty });
    let params = std::iter::once(env)
        .chain(db.types.list(params).iter().copied())
        .collect();
    Some((params, ret))
}

/// Where `item` is written, for a problem with it that has no place of
/// its own: a definition's name, or an expression computed at compile
/// time. Glue and closures are shown at the definition that holds them,
/// and glue at none.
pub fn item_at(db: &mut Db, item: Item) -> Option<(FileId, Span)> {
    match item {
        Item::Def(def) | Item::Closure(ClosureId { owner: def, .. }) => Some((db.def(def).file, db.def(def).name_span)),
        Item::Comptime(key) => {
            let file = db.def(key.owner).file;
            Some((file, db.file_ast(file).ast[key.expr].span))
        }
        Item::Glue(..) => None,
    }
}

/// The instance as text, such as `List(i64)::push`, `max<f64>` or
/// `main::closure#12`, for MIR text and messages.
pub fn show(db: &mut Db, id: InstanceId) -> String {
    let instance = db.instances.get(id);
    show_instance(db, &instance)
}

fn show_instance(db: &mut Db, instance: &Instance) -> String {
    match instance.item {
        Item::Def(def) => {
            let parent = generic_parent(db, def);
            let subst = subst(db, instance);
            let prefix = match parent {
                Some(parent) if db.def(parent).kind == DefKind::Impl => {
                    let self_ty = db.impl_header(parent).self_ty;
                    let self_ty = subst.ty(db, self_ty);
                    format!("{}::", display::show(db, self_ty))
                }
                Some(parent) => format!("{}::", def_name(db, parent)),
                None => String::new(),
            };
            let generics = db.generics(def);
            let own_count = generics.params.len();
            // A function that takes only `(...)` comptime parameters, such
            // as a type function, is written as its call.
            let called = (own_count > 0) && generics.params.iter().all(|param| param.position.is_some());
            let args = db.types.list(instance.args).to_vec();
            let own_args = args[(args.len() - own_count)..].iter().copied().enumerate();
            let own = display::show_args(db, def, own_args);
            let own = match (own.is_empty(), called) {
                (true, _) => String::new(),
                (false, true) => format!("({})", own.join(", ")),
                (false, false) => format!("<{}>", own.join(", ")),
            };
            format!("{prefix}{}{own}", def_name(db, def))
        }
        Item::Closure(closure) => {
            format!("{}::closure#{}", show_instance(db, &instance.holder()), closure.index)
        }
        Item::Glue(glue, ty) => format!("{}::<{}>", glue.name(), display::show(db, ty)),
        Item::Comptime(key) => {
            let owner = def_name(db, key.owner);
            format!("{owner}::comptime#{}", key.expr.index())
        }
    }
}

/// What stops an instance from being lowered (see `check`).
#[derive(Debug, Default)]
pub struct Problems {
    /// Errors inside the instance's body, each where it is: errors of
    /// checking it for its own arguments, and of computing its values.
    pub inside: Vec<Diagnostic>,
    /// A `where` predicate that fails for the instance's arguments,
    /// reported at the use that made it.
    pub at_use: Option<Diagnostic>,
}

/// Checks the instance `id` for its own arguments before it is lowered:
/// its `where` predicates and those of the impl or trait it is in, at
/// `at`, the use that made it; and, for a body checked per instance, that
/// check. Every value its body computes at compile time is computed too,
/// so lowering only reads them.
pub fn check(db: &mut Db, id: InstanceId, at: Option<(FileId, Span)>) -> Problems {
    let instance = db.instances.get(id);
    let at_use = match instance.item {
        Item::Def(def) => predicates::check(db, def, instance.args, at),
        _ => None,
    };
    let typed = typed(db, id);
    let generic = generic_typed(db, id);
    let mut inside: Vec<Diagnostic> = match Rc::ptr_eq(&typed, &generic) {
        true => Vec::new(),
        false => typed.diagnostics.clone(),
    };
    if inside.is_empty() && !matches!(instance.item, Item::Glue(..)) {
        inside = substitution_failures(db, &instance, &typed);
    }
    if inside.is_empty() && !matches!(instance.item, Item::Glue(..)) {
        inside = super::sized::failures(db, &instance, &typed);
    }
    if inside.is_empty() && !matches!(instance.item, Item::Glue(..)) {
        inside = super::bitcast::failures(db, &instance, &typed);
    }
    // Glue has no tree, and so no owner.
    if let (true, Some(owner)) = (inside.is_empty(), instance.owner()) {
        // A closure's arguments are those of the function that holds it,
        // whose tree holds the closure's body.
        let args = instance.args;
        let mut keys = Vec::new();
        typed.walk(|node| {
            if let TExprKind::Comptime(key) = typed[node].kind {
                keys.push(key);
            }
        });
        for key in keys {
            {
                match crate::comptime::evaluate(db, Item::Comptime(key), args).as_ref() {
                    Ok(_) => {}
                    Err(ConstError::Error(diagnostic)) => {
                        if !inside.contains(diagnostic) {
                            inside.push(diagnostic.clone());
                        }
                    }
                    Err(ConstError::Cycle) => {
                        let file = db.def(owner).file;
                        let span = db.file_ast(file).ast[key.expr].span;
                        inside.push(Diagnostic::comptime(file, span, ComptimeErrorKind::ConstCycle));
                    }
                    Err(ConstError::Reported(_)) => {}
                }
            }
        }
    }
    Problems { inside, at_use }
}

/// The values in the types of the instance's signature and body that
/// cannot be computed with its arguments, such as the length `N / D` with
/// `D := 0`, each reported where it is written.
fn substitution_failures(db: &mut Db, instance: &Instance, typed: &Thir) -> Vec<Diagnostic> {
    let subst = subst(db, instance);
    let mut types: Vec<TyId> = Vec::new();
    if let Item::Def(def) = instance.item
        && db.def(def).kind == DefKind::Fn
    {
        let sig = db.fn_sig(def);
        types.extend(sig.params.iter().copied());
        types.push(sig.ret);
    }
    types.extend(typed.exprs.iter().map(|node| node.ty));
    types.extend(typed.locals.iter().map(|local| local.ty));
    types.extend(typed.pats.iter().map(|pat| pat.ty));
    types.extend(typed.closures.iter().map(|closure| closure.ty));
    for ty in types {
        subst.ty(db, ty);
    }
    let mut failures = subst.failures();
    // Each value argument is a value of its parameter's type (spec 5.4.5).
    if let Some(owner) = instance.owner() {
        let params = instance_params(db, owner);
        for (param, &arg) in params.into_iter().zip(db.types.list(instance.args).to_vec().iter()) {
            let Arg::Value(value) = arg else { continue };
            let Some(value) = db.types.poly(value).as_constant() else { continue };
            let Some(ty) = crate::sema::items::param_type(db, param) else { continue };
            if db.types.mentions_params(ty) {
                continue;
            }
            if let Some((value, ty)) = crate::sema::values::mismatch(db, value, ty) {
                let (file, span) = (db.def(owner).file, db.def(owner).name_span);
                let kind = crate::sema::errors::SemaErrorKind::NotAValueOf { value, ty };
                let diagnostic = Diagnostic::sema(file, span, kind);
                let _ = db.late_diagnostic(diagnostic.clone());
                if !failures.contains(&diagnostic) {
                    failures.push(diagnostic);
                }
            }
        }
    }
    failures
}

/// The checked body an instance lowers from: the body checked once for
/// every instance, or, when that body depends on its generic arguments
/// (`Thir::per_instance`), the copy checked for this instance. A
/// closure lowers from the body of the function that holds it, as that
/// function's instance with the same arguments sees it.
pub fn typed(db: &mut Db, id: InstanceId) -> Rc<Thir> {
    let generic = generic_typed(db, id);
    if !generic.per_instance {
        return generic;
    }
    let instance = db.instances.get(id);
    match instance.item {
        Item::Closure(_) => {
            let owner = db.instances.intern(instance.holder());
            db.typed_instance(owner)
        }
        _ => db.typed_instance(id),
    }
}

/// The body the instance's item is checked as once for every instance:
/// a closure's is the body of the function that holds it.
pub fn generic_typed(db: &mut Db, id: InstanceId) -> Rc<Thir> {
    match db.instances.get(id).item {
        Item::Def(def) => db.typed_body(def),
        Item::Closure(closure) => db.typed_body(closure.owner),
        Item::Comptime(key) => db.typed_comptime(key),
        Item::Glue(..) => Rc::default(),
    }
}
