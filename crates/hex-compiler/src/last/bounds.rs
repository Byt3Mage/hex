//! Whether the types and functions that an instance names meet what is asked of them.
//!
//! What the declaration of a function or a type asks for is asked here of the arguments
//! themselves, each time anew for new arguments. The traits that memory depends on have
//! their own answers here, by the parts of a type (`Asked::is`). For all others, the
//! impl table tells.

use hex_syntax::{
    fx::{HashMap, HashSet},
    list::List,
    span::Span,
};

use super::Found;
use crate::{
    bodies::tree::FnRef,
    db::Db,
    mir::{
        AsmBind, Body, Callee, ConstKind, Convert, Operand, PlaceId, Step, Stmt, Value,
        instance::{Code, Instance, Intrinsic, Target},
    },
    resolve::{DefId, DefKind},
    types::{
        items::ParamKind,
        subst::{Fit, Subst},
        traits,
        ty::{Arg, Bounds, GenericId, TraitRef, TyId, TyKind},
    },
};

/// A trait of `core` that says something about the memory of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Mark {
    Copy,
    Bits,
    Send,
    Sync,
}

/// What was asked before.
#[derive(Default)]
pub struct Asked {
    fns: HashSet<FnRef>,
    tys: HashSet<TyId>,
    /// Pointers that become pointers to an `any(...)`, with those.
    objects: HashSet<(TyId, TyId)>,
    statics: HashSet<DefId>,
    /// What ran in the compiler.
    pub(super) computed: HashSet<Code>,
    marks: HashMap<(Mark, TyId), bool>,
    /// Those of `marks` that were answered since the question that is being answered.
    assumed: Vec<(Mark, TyId)>,
}

pub fn check(db: &mut Db, instance: &Instance, asked: &mut Asked) -> Vec<Found> {
    let mut found = Vec::new();
    let (body, tables) = (instance.body(), &instance.tables);
    let mut say = |span: Option<Span>, what: String| found.push(Found { span, what });
    for &ty in &tables.tys {
        asked.ty(db, ty, &mut |what| say(None, what));
    }
    for (&callee, &target) in tables.calls.iter().zip(instance.targets()) {
        let mut say = |what| say(None, what);
        match callee {
            Callee::Fn(of) => asked.function(db, of, &mut say),
            Callee::Value { ty, kind } => {
                if let TyKind::Closure { id, .. } = db.types.kind(ty)
                    && db.closures[id.0 as usize].kind.is_none_or(|own| own > kind)
                {
                    say(format!("`{}` is called as a `{kind:?}`, which it is not", db.show(ty)));
                }
            }
            Callee::Later(_) | Callee::Compare { .. } => {}
        }
        match target {
            Target::Code(Code::Fn(of)) | Target::Dynamic(of) => asked.function(db, of, &mut say),
            Target::Intrinsic(Intrinsic::Bitcast, of) => same_size(db, of, &mut say),
            _ => {}
        }
    }
    for constant in &tables.consts {
        let mut say = |what| say(None, what);
        match constant.kind {
            ConstKind::Item { of, .. } | ConstKind::Fn(of) => asked.function(db, of, &mut say),
            _ => {}
        }
        if let ConstKind::Item { by_ref: true, .. } | ConstKind::Computed { by_ref: true, .. } = constant.kind
            && let TyKind::Ref { to, .. } = db.types.kind(constant.ty)
            && !asked.is(db, Mark::Sync, to)
        {
            say(format!(
                "static data of the type `{}`, which is not `Sync`",
                db.show(to)
            ));
        }
    }
    for place in &body.places {
        if let Step::Static(def) = place.step
            && asked.statics.insert(def)
            // Only `unsafe` code uses one that other code has.
            && db.foreign_abi(def).is_none()
            && !db.has_attr(def, "thread_local")
            && !asked.is(db, Mark::Sync, tables[place.ty])
        {
            say(None, format!("the static `{}`, which is not `Sync`", db.path(def)));
        }
    }
    for (&stmt, &span) in body.stmts.iter().zip(&body.spans) {
        if let Stmt::Set {
            to,
            value: Value::Convert(Convert::Object | Convert::Upcast, from),
        } = stmt
        {
            let from = match from {
                Operand::Copy(place) | Operand::Move(place) => tables[body[place].ty],
                Operand::Const(constant) => tables[constant].ty,
            };
            asked.object(db, from, tables[body[to].ty], &mut |what| say(Some(span), what));
        }
        copies(body, stmt, &mut |place| {
            let ty = tables[body[place].ty];
            if !asked.is(db, Mark::Copy, ty) {
                say(Some(span), format!("a `{}` is copied", db.show(ty)));
            }
        });
    }
    found
}

/// Calls `f` with each place whose value `stmt` copies.
fn copies(body: &Body, stmt: Stmt, f: &mut dyn FnMut(PlaceId)) {
    let mut operand = |operand: Operand| {
        if let Operand::Copy(place) = operand {
            f(place);
        }
    };
    match stmt {
        Stmt::Set { value, .. } => match value {
            Value::Use(a) | Value::Unary(_, a) | Value::Convert(_, a) => operand(a),
            Value::Variant { payload: a, .. } => operand(a),
            Value::Binary(_, a, b) => [a, b].into_iter().for_each(operand),
            Value::Build(parts) => body[parts].iter().copied().for_each(operand),
            Value::Repeat { value, .. } => {
                operand(value);
                // Every element after the first is a copy.
                if let Operand::Move(place) = value {
                    f(place);
                }
            }
            Value::Borrow { .. } | Value::Address { .. } | Value::Tag(_) | Value::Len(_) | Value::TypeOf(_) => {}
        },
        Stmt::Call { args, .. } => body[args].iter().copied().for_each(operand),
        Stmt::Asm(asm) => {
            for &(_, bind) in &body[asm].binds {
                if let AsmBind::In(value) = bind {
                    operand(value);
                }
            }
        }
        Stmt::Drop(_) | Stmt::Bounds(_) | Stmt::End(_) | Stmt::Use(_) => {}
    }
}

fn same_size(db: &mut Db, of: FnRef, say: &mut dyn FnMut(String)) {
    let tys = db.types.list(of.args).to_vec();
    let [Arg::Ty(a), Arg::Ty(b)] = tys[..] else {
        return say("a bitcast is between two types".to_string());
    };
    let mut size = |ty: TyId| db.layout(ty).ok().map(|layout| layout.size);
    let sizes = (size(a), size(b));
    if sizes.0.is_none() || (sizes.0 != sizes.1) {
        say(format!("a `{}` becomes a `{}` of another size", db.show(a), db.show(b)));
    }
}

impl Asked {
    /// Every type that is given arguments in `ty` meets what its declaration asks for.
    fn ty(&mut self, db: &mut Db, ty: TyId, say: &mut dyn FnMut(String)) {
        if !self.tys.insert(ty) {
            return;
        }
        let kind = db.types.kind(ty);
        if let TyKind::Named { def, args } = kind {
            self.declared(db, def, &Subst::of(def, args), false, &|db| db.show(ty), say);
        }
        let mut parts = Vec::new();
        db.types.each_part(kind, &mut |part| {
            if let Arg::Ty(part) = part {
                parts.push(part);
            }
        });
        for part in parts {
            self.ty(db, part, say);
        }
    }

    /// The arguments of `of` meet what its declaration, and the impl or the trait that it
    /// is in, ask for.
    fn function(&mut self, db: &mut Db, of: FnRef, say: &mut dyn FnMut(String)) {
        if of.args.is_empty() || !self.fns.insert(of) {
            return;
        }
        let is_computed = db.is_made_value(of.def);
        let def = db.written_as(of.def);
        let subst = db.member_subst(def, of.args);
        let what = |db: &Db| db.show_member(def, of.args);
        for owner in [Some(def), db.impl_or_trait(def)].into_iter().flatten() {
            self.declared(db, owner, &subst, is_computed, &what, say);
        }
    }

    /// What the parameters of `owner` and its `where` ask of the arguments in `subst`.
    ///
    /// A value that was computed for a body has nothing in the place of a parameter that it
    /// does not read (`Db::unread`), of which nothing is asked. What the body itself was
    /// given is asked where the body is.
    fn declared(
        &mut self,
        db: &mut Db,
        owner: DefId,
        subst: &Subst,
        is_computed: bool,
        what: &dyn Fn(&Db) -> String,
        say: &mut dyn FnMut(String),
    ) {
        let generics = db.generics(owner);
        let mut reads_all = true;
        for (index, param) in generics.params.iter().enumerate() {
            let ParamKind::Type(bounds) = param.kind else { continue };
            let own = db.types.intern(TyKind::Param(GenericId { owner, index: index as u32 }));
            let ty = subst.ty(db, None, own);
            if is_computed && (Arg::Ty(ty) == db.unread(Arg::Ty(ty))) {
                reads_all = false;
                continue;
            }
            let bounds = subst.bounds(db, None, bounds);
            if let Some(bound) = self.unmet(db, bounds, ty) {
                say(format!(
                    "`{}` is not `{bound}`, which `{}` asks for",
                    db.show(ty),
                    what(db)
                ));
            }
        }
        for &fact in generics.facts.iter().filter(|_| reads_all) {
            if let Some(fact) = traits::false_fact(db, None, subst, fact) {
                say(format!("the `where` of `{}` does not hold: {fact}", what(db)));
            }
        }
    }

    /// What the pointer `from` points at has every trait of the `any(...)` that `to` points
    /// at.
    fn object(&mut self, db: &mut Db, from: TyId, to: TyId, say: &mut dyn FnMut(String)) {
        if !self.objects.insert((from, to)) {
            return;
        }
        let pointee = |db: &Db, ty: TyId| {
            let mut kind = db.types.kind(ty);
            // The pointer in an optional one
            if let TyKind::Named { args, .. } = kind
                && let Some(&Arg::Ty(ty)) = db.types.list(args).first()
            {
                kind = db.types.kind(ty);
            }
            match kind {
                TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => Some(to),
                _ => None,
            }
        };
        let (Some(own), Some(object)) = (pointee(db, from), pointee(db, to)) else {
            return say(format!("`{}` is no pointer", db.show(from)));
        };
        let TyKind::Any { traits, .. } = db.types.kind(object) else {
            return say(format!("`{}` is no pointer to an `any`", db.show(to)));
        };
        let unmet = match db.types.kind(own) {
            // It only leaves out some of the traits that the vtable is for.
            TyKind::Any { traits: own_traits, .. } => {
                let all = traits::elaborate(db, None, own_traits, own);
                let wanted = db.types.list(traits).to_vec();
                let mut wanted = wanted.into_iter().map(|id| db.types.trait_ref(id));
                let left = wanted.find(|wanted| {
                    !all.iter()
                        .any(|own| (own.def == wanted.def) && (own.args == wanted.args) && (own.fixed == wanted.fixed))
                });
                left.map(|bound| db.show_trait(bound))
            }
            _ => self.unmet(db, Bounds { traits, outlives: List::EMPTY }, own),
        };
        if let Some(bound) = unmet {
            say(format!(
                "`{}` is not `{bound}`, and becomes a `{}`",
                db.show(own),
                db.show(object)
            ));
        }
    }

    /// The first of `bounds` that `ty` does not meet.
    fn unmet(&mut self, db: &mut Db, bounds: Bounds, ty: TyId) -> Option<String> {
        for index in 0..bounds.traits.len() {
            let id = db.types.at(bounds.traits, index);
            let trait_ref = db.types.trait_ref(id);
            if !self.implements(db, trait_ref, ty) {
                return Some(db.show_trait(trait_ref));
            }
        }
        None
    }

    fn implements(&mut self, db: &mut Db, trait_ref: TraitRef, ty: TyId) -> bool {
        let mark = match db.core_name(trait_ref.def) {
            Some("Copy") => Mark::Copy,
            Some("Bits") => Mark::Bits,
            Some("Send") => Mark::Send,
            Some("Sync") => Mark::Sync,
            _ => {
                let fits = traits::unmet(db, None, trait_ref, ty).is_none();
                let fixed = db.types.list(trait_ref.fixed).to_vec();
                return fits
                    && fixed.into_iter().all(|(item, wanted)| match wanted {
                        Arg::Value(wanted) => {
                            traits::value_fits(db, None, (ty, trait_ref.args), item, wanted) == Fit::Yes
                        }
                        _ => true,
                    });
            }
        };
        self.is(db, mark, ty)
    }

    /// Whether every value of the type `ty` is what `mark` says.
    fn is(&mut self, db: &mut Db, mark: Mark, ty: TyId) -> bool {
        if let Some(&known) = self.marks.get(&(mark, ty)) {
            return known;
        }
        // A type that comes back to itself has the mark unless another part says no.
        let start = self.assumed.len();
        self.assumed.push((mark, ty));
        self.marks.insert((mark, ty), true);
        let is = hex_syntax::stack::deep(|| self.find(db, mark, ty));
        if !is {
            // Each yes since then may have rested on this one.
            for own in self.assumed.drain(start..) {
                if self.marks.get(&own) == Some(&true) {
                    self.marks.remove(&own);
                }
            }
            self.marks.insert((mark, ty), false);
        } else if start == 0 {
            self.assumed.clear();
        }
        is
    }

    fn find(&mut self, db: &mut Db, mark: Mark, ty: TyId) -> bool {
        let is_shared = matches!(mark, Mark::Send | Mark::Sync);
        match db.types.kind(ty) {
            TyKind::Int { bits, .. } => (mark != Mark::Bits) || matches!(bits, 8 | 16 | 32 | 64),
            TyKind::Size { .. } | TyKind::Float { .. } => true,
            TyKind::Bool | TyKind::Char | TyKind::Void | TyKind::Never => mark != Mark::Bits,
            TyKind::Pattern { .. } => mark != Mark::Bits,
            TyKind::Str => is_shared,
            TyKind::Fn { .. } | TyKind::FnDef { .. } | TyKind::Type(_) | TyKind::Module => mark != Mark::Bits,
            TyKind::Raw { .. } => mark == Mark::Copy,
            TyKind::Ref { mutable, to, .. } => match mark {
                Mark::Copy => !mutable,
                Mark::Bits => false,
                Mark::Send if mutable => self.is(db, Mark::Send, to),
                Mark::Send | Mark::Sync => self.is(db, Mark::Sync, to),
            },
            TyKind::Own(to) => is_shared && self.is(db, mark, to),
            TyKind::Array(elem, _) | TyKind::Simd(elem, _) => self.is(db, mark, elem),
            TyKind::Slice(elem) => is_shared && self.is(db, mark, elem),
            TyKind::Any { traits, .. } => {
                let name = match mark {
                    Mark::Send => "Send",
                    Mark::Sync => "Sync",
                    Mark::Copy | Mark::Bits => return false,
                };
                let all = traits::elaborate(db, None, traits, ty);
                all.into_iter().any(|own| db.core_name(own.def) == Some(name))
            }
            TyKind::Record { .. } | TyKind::Closure { .. } => {
                let is_packed = (mark != Mark::Bits) || has_no_padding(db, ty);
                is_packed && self.parts_are(db, mark, ty)
            }
            TyKind::Named { def, args } => self.named(db, mark, ty, def, args),
            _ => false,
        }
    }

    fn named(&mut self, db: &mut Db, mark: Mark, ty: TyId, def: DefId, args: List<Arg>) -> bool {
        let (name, needs_impl) = match mark {
            Mark::Copy => ("Copy", true),
            Mark::Bits => ("Bits", true),
            Mark::Send => ("Send", false),
            Mark::Sync => ("Sync", false),
        };
        let core = |db: &mut Db, name: &str| db.core_def(name).expect("a program has these traits");
        let trait_def = core(db, name);
        if needs_impl {
            let drop = core(db, "Drop");
            if traits::impl_for(db, drop, def).is_some() {
                return false;
            }
        }
        match traits::impl_for(db, trait_def, def) {
            // An `unsafe impl` says it of what its parts do not.
            Some(own) => self.impl_holds(db, own, args) && (is_promise(mark) || self.parts_are(db, mark, ty)),
            None if needs_impl || (db.def(def).kind == DefKind::ForeignType) => false,
            None if (mark == Mark::Sync) && (db.core_name(def) == Some("UnsafeCell")) => false,
            None => self.parts_are(db, mark, ty),
        }
    }

    fn parts_are(&mut self, db: &mut Db, mark: Mark, ty: TyId) -> bool {
        let parts = db.held(ty);
        parts.iter().all(|&part| self.is(db, mark, part))
    }

    /// Whether what the impl `own` of a marker asks for holds, where `args` are those of
    /// the type.
    fn impl_holds(&mut self, db: &mut Db, own: DefId, args: List<Arg>) -> bool {
        let header = db.impl_header(own);
        let TyKind::Named { args: named, .. } = db.types.kind(header.self_ty) else { return false };
        let own_args = db.identity_args(own);
        let mut given = db.types.list(own_args).to_vec();
        for (param, arg) in given.iter_mut().enumerate() {
            let at = (0..named.len()).find(|&at| is_param(db, db.types.at(named, at), own, param));
            let Some(at) = at else { return false };
            *arg = db.types.at(args, at);
        }
        let subst = Subst::of(own, db.types.list_of(&given));
        let mut is_met = true;
        self.declared(db, own, &subst, false, &|_| String::new(), &mut |_| is_met = false);
        is_met
    }
}

/// Whether an impl of the marker is a promise, which no field can break.
fn is_promise(mark: Mark) -> bool {
    matches!(mark, Mark::Send | Mark::Sync | Mark::Bits)
}

/// Whether `arg`, in the header of the impl `own`, is its parameter `param`.
fn is_param(db: &Db, arg: Arg, own: DefId, param: usize) -> bool {
    let is_own = |id: GenericId| (id.owner == own) && (id.index as usize == param);
    match arg {
        Arg::Ty(ty) => matches!(db.types.kind(ty), TyKind::Param(id) if is_own(id)),
        Arg::Value(value) => db.types.value(value).as_param().is_some_and(is_own),
        Arg::Origin(_) => true,
    }
}

fn has_no_padding(db: &mut Db, ty: TyId) -> bool {
    let parts = db.held(ty);
    let mut sum = 0;
    for &part in parts.iter() {
        match db.layout(part) {
            Ok(layout) => sum += layout.size,
            Err(_) => return false,
        }
    }
    db.layout(ty).is_ok_and(|layout| layout.size == sum)
}
