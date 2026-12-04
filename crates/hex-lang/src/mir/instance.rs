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

use std::{collections::HashMap, rc::Rc};

use super::glue::{self, Glue};
use crate::{
    comptime::{ConstError, errors::ComptimeErrorKind, statics::StaticId},
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind, LocalId},
    sema::{
        display::{self, def_name},
        predicates,
        subst::Subst,
        thir::{Comptime, TypedBody},
        ty::{Arg, ClosureId, GenericId, TyId, TyKind},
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
}

/// An interned environment of a `ComptimeExpr`: a list of locals with what
/// each holds, sorted by local.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EnvId(u32);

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
    fn default() -> Envs {
        let mut envs = Envs { list: Vec::new(), ids: HashMap::new() };
        let empty = envs.intern(Vec::new());
        assert_eq!(empty, EnvId::EMPTY);
        envs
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
        let id = EnvId(u32::try_from(self.list.len()).expect("fewer than 2^32 environments"));
        self.list.push(entries.clone());
        self.ids.insert(entries, id);
        id
    }

    pub fn get(&self, id: EnvId) -> Rc<[(LocalId, EnvValue)]> {
        self.list[id.0 as usize].clone()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Instance {
    pub item: Item,
    /// Every generic argument, in the order the module doc gives. All are
    /// concrete: no generic parameter or inference variable is left. The
    /// one exception is an `Item::Comptime` that depends on no generic
    /// parameter, which a generic body computes with its own parameters
    /// as arguments; nothing it computes reads them.
    pub args: Box<[Arg]>,
}

impl Instance {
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

/// An interned instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct InstanceId(u32);

/// Every instance of the compilation, each stored once.
#[derive(Default)]
pub struct Instances {
    list: Vec<Instance>,
    ids: HashMap<Instance, InstanceId>,
}

impl Instances {
    /// The id of `instance`, adding it on first use.
    pub fn intern(&mut self, instance: Instance) -> InstanceId {
        if let Some(&id) = self.ids.get(&instance) {
            return id;
        }
        let id = InstanceId(self.list.len() as u32);
        self.list.push(instance.clone());
        self.ids.insert(instance, id);
        id
    }

    pub fn get(&self, id: InstanceId) -> &Instance {
        &self.list[id.0 as usize]
    }
}

pub use crate::sema::items::generic_parent;

/// The generic parameters an instance of an item declared in `owner`
/// gives arguments to, in instance order: those of the impl or trait
/// `owner` is declared in, the trait's `Self`, then `owner`'s own.
pub fn params(db: &mut Db, owner: DefId) -> Vec<GenericId> {
    let mut params = Vec::new();
    if let Some(parent) = generic_parent(db, owner) {
        let count = db.generics(parent).params.len();
        params.extend((0..count).map(|index| GenericId { owner: parent, index: index as u32 }));
        if db.def(parent).kind == DefKind::Trait {
            params.push(GenericId { owner: parent, index: GenericId::SELF });
        }
    }
    let count = db.generics(owner).params.len();
    params.extend((0..count).map(|index| GenericId { owner, index: index as u32 }));
    params
}

/// The substitution that turns the instance's declaration into the
/// instance: each generic parameter of the owner, its parent and the
/// parent's `Self`, mapped to its argument.
pub fn subst(db: &mut Db, instance: &Instance) -> Subst {
    let Some(owner) = instance.owner() else { return Subst::new() };
    let params = params(db, owner);
    assert_eq!(
        params.len(),
        instance.args.len(),
        "an instance has exactly one argument per generic parameter"
    );
    let mut subst = Subst::new();
    for (param, arg) in params.into_iter().zip(instance.args.iter()) {
        subst.insert(param, arg.clone());
    }
    subst
}

/// The parameter types and return type of the instance's body. A
/// constant's body takes nothing and returns its value. A closure's
/// body takes a reference to the closure value first, which is how it
/// reaches its captured values, then the closure's own parameters; this
/// matches `Call::call(f: &Self, ...)`.
pub fn signature(db: &mut Db, id: InstanceId) -> (Box<[TyId]>, TyId) {
    let instance = db.instances.get(id).clone();
    let subst = subst(db, &instance);
    match instance.item {
        // A constant's body computes its value from nothing.
        Item::Def(def) if db.def(def).kind == DefKind::Const => {
            let ty = db.const_type(def).expect("lowered constants have a type");
            (Box::new([]), subst.ty(db, ty))
        }
        Item::Def(def) => {
            let sig = db.fn_sig(def);
            let params = sig.params.iter().map(|&param| subst.ty(db, param)).collect();
            (params, subst.ty(db, sig.ret))
        }
        Item::Closure(closure) => {
            let owner = db.instances.intern(Instance {
                item: Item::Def(closure.owner),
                args: instance.args.clone(),
            });
            let declared = typed(db, owner).tables(closure.frame).expr_ty[&closure.expr];
            let ty = subst.ty(db, declared);
            let TyKind::Closure { params, ret, .. } = db.types.kind(ty).clone() else {
                unreachable!("a closure expression has a closure type")
            };
            let env = db.types.intern(TyKind::Ref { mutable: false, to: ty });
            let params = std::iter::once(env).chain(params.iter().copied()).collect();
            (params, ret)
        }
        Item::Glue(glue, ty) => glue::signature(db, glue, ty),
        Item::Comptime(key) => {
            let ty = match key.ty {
                Some(ty) => ty,
                None => db.typed_comptime(key).value_ty,
            };
            (Box::new([]), subst.ty(db, ty))
        }
    }
}

/// The instance as text, such as `Vec(i64)::push`, `max<f64>` or
/// `main::closure#12`, for MIR text and messages.
pub fn show(db: &mut Db, id: InstanceId) -> String {
    let instance = db.instances.get(id).clone();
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
            let own_count = db.generics(def).params.len();
            let own = &instance.args[(instance.args.len() - own_count)..];
            let own: Vec<String> = own
                .iter()
                .map(|arg| match arg {
                    Arg::Ty(ty) => display::show(db, *ty),
                    Arg::Value(value) => display::show_value(db, value),
                })
                .collect();
            let own = if own.is_empty() { String::new() } else { format!("<{}>", own.join(", ")) };
            format!("{prefix}{}{own}", def_name(db, def))
        }
        Item::Closure(closure) => {
            let owner = Instance {
                item: Item::Def(closure.owner),
                args: instance.args.clone(),
            };
            format!("{}::closure#{}", show_instance(db, &owner), closure.expr.index())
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
    let instance = db.instances.get(id).clone();
    let at_use = match instance.item {
        Item::Def(def) => predicates::check(db, def, &instance.args, at),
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
        let owner = instance.owner().expect("only glue has no owner");
        // A closure's arguments are those of the function that holds it,
        // whose values its tables record.
        let args = instance.args.clone();
        for frame in &typed.frames {
            for comptime in frame.tables.comptime.values() {
                let Comptime::Value(key) = comptime else { continue };
                debug_assert_eq!(key.owner, owner);
                let value = db
                    .instances
                    .intern(Instance { item: Item::Comptime(*key), args: args.clone() });
                match db.const_eval(value).as_ref() {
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
                    Err(ConstError::Reported) => {}
                }
            }
        }
    }
    Problems { inside, at_use }
}

/// The values in the types of the instance's signature and body that
/// cannot be computed with its arguments, such as the length `N / D` with
/// `D := 0`, each reported where it is written.
fn substitution_failures(db: &mut Db, instance: &Instance, typed: &TypedBody) -> Vec<Diagnostic> {
    let subst = subst(db, instance);
    let mut types: Vec<TyId> = Vec::new();
    if let Item::Def(def) = instance.item
        && db.def(def).kind == DefKind::Fn
    {
        let sig = db.fn_sig(def);
        types.extend(sig.params.iter().copied());
        types.push(sig.ret);
    }
    for frame in &typed.frames {
        let tables = &frame.tables;
        types.extend(tables.expr_ty.values().copied());
        types.extend(tables.local_ty.values().copied());
        types.extend(tables.pat_ty.values().copied());
        types.extend(tables.coerced.values().map(|&(_, ty)| ty));
    }
    for ty in types {
        subst.ty(db, ty);
    }
    let mut failures = subst.failures();
    if failures.is_empty() && subst.overflowed() {
        let owner = instance.owner().expect("glue is not substituted");
        let (file, span) = (db.def(owner).file, db.def(owner).name_span);
        failures.push(Diagnostic::sema(
            file,
            span,
            crate::sema::errors::SemaErrorKind::ValueOverflow,
        ));
    }
    failures
}

/// The checked body an instance lowers from: the body checked once for
/// every instance, or, when that body depends on its generic arguments
/// (`TypedBody::per_instance`), the copy checked for this instance. A
/// closure lowers from the body of the function that holds it, as that
/// function's instance with the same arguments sees it.
pub fn typed(db: &mut Db, id: InstanceId) -> Rc<TypedBody> {
    let generic = generic_typed(db, id);
    if !generic.per_instance {
        return generic;
    }
    let instance = db.instances.get(id).clone();
    match instance.item {
        Item::Closure(closure) => {
            let owner = db.instances.intern(Instance {
                item: Item::Def(closure.owner),
                args: instance.args.clone(),
            });
            db.typed_instance(owner)
        }
        _ => db.typed_instance(id),
    }
}

/// The body the instance's item is checked as once for every instance:
/// a closure's is the body of the function that holds it.
pub fn generic_typed(db: &mut Db, id: InstanceId) -> Rc<TypedBody> {
    match db.instances.get(id).item {
        Item::Def(def) => db.typed_body(def),
        Item::Closure(closure) => db.typed_body(closure.owner),
        Item::Comptime(key) => db.typed_comptime(key),
        Item::Glue(..) => Rc::default(),
    }
}
