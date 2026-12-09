//! Trait objects: the vtables behind a reference to `any(..)`, and the
//! routes code takes through them.
//!
//! A reference to `any(T1, .., Tn)` is the data address, then one vtable
//! address per listed trait, in the type's order (`object_traits`). A
//! reference to the bare `any` carries one vtable, for no trait. Each
//! vtable belongs to one concrete type seen as `any(X)` for a single trait
//! `X`, or as `any`, and is laid out as:
//!
//! - a header of three words: the type id, the size, and the address of
//!   the type's `TypeInfo`, so every vtable also serves as one for `any`;
//! - the words of the vtable for `X`'s first supertrait, inline, so a
//!   vtable for `X` also serves for that trait, and for its first
//!   supertrait in turn;
//! - a function reference for each of `X`'s own methods, in declaration
//!   order;
//! - the address of the type's vtable for each other supertrait of `X`,
//!   in declaration order.
//!
//! A first supertrait is reached by address instead when following first
//! supertraits from it leads back to the trait (traits that require each
//! other), so every layout is finite. That choice depends on the trait
//! alone, so a trait's words are the same inlined or on their own.
//!
//! A vtable holds a trait's dynamic methods only (`sema::objects`).
//!
//! A dynamic call and an upcast follow a `Route`: which of the reference's
//! vtables to start from, then which supertrait addresses to load, fewest
//! loads first. The layout depends only on the traits, so the compiler
//! works routes out from the `any(..)` type alone.

use super::{
    body::{Block, Body, Local, Lowering},
    instance::{self, Instance, InstanceId, Item},
    operand::Operand,
    place::Place,
    resolve::{self, Resolved, Unresolved},
    stmt::{Callee, Rvalue, Stmt, Terminator},
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind},
    sema::{
        objects, traits,
        ty::{Arg, GenericId, List, TraitRef, TyId, TyKind},
    },
};

/// The words of a vtable's header: type id, size and `&TypeInfo`.
pub const HEADER_WORDS: u32 = 3;
/// Where a vtable's `&TypeInfo` is.
pub const INFO_OFFSET: u64 = 16;

/// A word of a vtable after its header, the same for every type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Slot {
    /// A method of the trait `of`.
    Method { method: DefId, of: TraitRef },
    /// The address of the vtable for this supertrait.
    Super(TraitRef),
}

/// The layout of a vtable for one trait.
#[derive(Clone, Debug, Default)]
pub struct Shape {
    /// The words after the header.
    pub slots: Vec<Slot>,
    /// The traits the vtable serves: the trait, then each first
    /// supertrait inlined into it.
    pub serves: Vec<TraitRef>,
}

/// A word of a concrete vtable after its header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Word {
    Method(InstanceId),
    /// A method whose body could not be chosen for the type: a compiler
    /// bug, kept with the database as an internal error, which stops the
    /// compile.
    Unresolved,
    /// The address of the same type's vtable as this `any(Y)`.
    Super(TyId),
}

/// A table of method functions for one concrete type seen as `any(X)` or
/// as `any`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vtable {
    /// The concrete type behind the reference.
    pub ty: TyId,
    /// `any(X)` for one trait, or the bare `any`.
    pub any: TyId,
    pub words: Box<[Word]>,
}

/// How to reach a vtable from a reference to `any(..)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Route {
    /// Which of the reference's vtables to start from, counting from 0.
    pub part: u32,
    /// The slots (after the header) of supertrait addresses to load, in
    /// turn.
    pub loads: Box<[u32]>,
}

/// The `any` types whose vtables a reference to `any` carries, in order:
/// `any(X)` for each listed trait, or the bare `any` when none is listed.
/// A type that is no `any(..)` has none.
pub fn parts(db: &mut Db, any: TyId) -> Vec<TyId> {
    let TyKind::Any(traits) = db.types.kind(any) else { return Vec::new() };
    if traits.is_empty() {
        return vec![any];
    }
    (0..traits.len())
        .map(|i| {
            let trait_ref = db.types.trait_ref(db.types.at(traits, i));
            single(db, trait_ref)
        })
        .collect()
}

/// `any(trait_ref)`.
pub fn single(db: &mut Db, trait_ref: TraitRef) -> TyId {
    let id = db.types.intern_trait_ref(trait_ref);
    let traits = db.types.intern_list(&[id]);
    db.types.intern(TyKind::Any(traits))
}

/// The layout of a vtable for `trait_ref`, with `Self` as `self_ty`.
pub fn shape(db: &mut Db, self_ty: TyId, trait_ref: TraitRef) -> Shape {
    let mut shape = Shape::default();
    fill(db, self_ty, trait_ref, &mut shape);
    shape
}

/// Appends the layout of `trait_ref` to `shape`.
fn fill(db: &mut Db, self_ty: TyId, trait_ref: TraitRef, shape: &mut Shape) {
    crate::stack::deep(|| {
        shape.serves.push(trait_ref);
        let supers = traits::supertraits(db, trait_ref, self_ty);
        let inline = match supers.first() {
            Some(&first) if !first_chain(db, first).contains(&trait_ref.def) => Some(first),
            _ => None,
        };
        if let Some(first) = inline {
            fill(db, self_ty, first, shape);
        }
        for method in db.trait_def(trait_ref.def).methods.clone() {
            if objects::dynamic(db, method).is_ok() {
                shape.slots.push(Slot::Method { method, of: trait_ref });
            }
        }
        let others = match inline {
            Some(_) => &supers[1..],
            None => &supers[..],
        };
        shape.slots.extend(others.iter().copied().map(Slot::Super));
    })
}

/// `trait_ref`'s trait, then its first supertrait, and that one's first
/// supertrait, until one repeats.
fn first_chain(db: &mut Db, trait_ref: TraitRef) -> Vec<DefId> {
    let mut chain = vec![trait_ref.def];
    let mut def = trait_ref.def;
    while let Some(first) = db.trait_def(def).supers.first().map(|first| first.def) {
        if chain.contains(&first) {
            break;
        }
        chain.push(first);
        def = first;
    }
    chain
}

/// The vtable of `ty` seen as `any`, which is `any(X)` or the bare `any`,
/// as `parts` and the supertrait words of vtables give them; `None` for
/// any other type.
pub fn vtable(db: &mut Db, ty: TyId, any: TyId) -> Option<Vtable> {
    let TyKind::Any(traits) = db.types.kind(any) else { return None };
    let words = match traits.len() {
        0 => Box::new([]) as Box<[Word]>,
        1 => {
            let trait_ref = db.types.trait_ref(db.types.at(traits, 0));
            shape(db, ty, trait_ref)
                .slots
                .into_iter()
                .map(|slot| match slot {
                    Slot::Method { method, of } => method_word(db, method, ty, of),
                    Slot::Super(sup) => Word::Super(single(db, sup)),
                })
                .collect()
        }
        _ => return None,
    };
    Some(Vtable { ty, any, words })
}

/// The word a vtable of `ty` holds for `method` of `of`: the function
/// that runs it.
fn method_word(db: &mut Db, method: DefId, ty: TyId, of: TraitRef) -> Word {
    let found = match resolve::trait_method(db, method, ty, of.args, List::EMPTY) {
        Ok(Resolved::Fn(id) | Resolved::Intrinsic(_, id)) => Ok(id),
        // The trait's declaration, whose body the compiler supplies.
        Ok(Resolved::Builtin) => {
            let args = db.types.join(of.args, Some(Arg::Ty(ty)), List::EMPTY);
            Instance::new(db, Item::Def(method), args)
                .map(|instance| db.instances.intern(instance))
                .map_err(Unresolved::from)
        }
        Err(unresolved) => Err(unresolved),
    };
    match found {
        Ok(id) => Word::Method(id),
        Err(unresolved) => {
            let at = instance::item_at(db, Item::Def(method));
            let _ = unresolved.report(db, at);
            Word::Unresolved
        }
    }
}

/// What a route search looks for.
enum Goal {
    Method(DefId),
    Trait(TraitRef),
}

/// The route and slot of `method` on a reference to the `any(..)` type
/// `object`; `None` when `object` is no `any(..)`, or `method` is no
/// dynamic method of its traits or of the traits they require. A dynamic
/// call the checker allows names a dynamic method of the object's traits
/// (`sema::objects`), and so does a trait method whose `Self` is an
/// `any(..)` that implements its trait, since such an `any(..)` holds
/// every method of the trait dynamically; `vtable::shape` gives every
/// dynamic method of a trait and its supertraits a slot.
pub fn method_route(db: &mut Db, object: TyId, method: DefId) -> Option<(Route, u32)> {
    let TyKind::Any(traits) = db.types.kind(object) else { return None };
    let mut best: Option<(Route, u32)> = None;
    for part in 0..traits.len() {
        let trait_ref = db.types.trait_ref(db.types.at(traits, part));
        if let Some((loads, slot)) = search(db, object, trait_ref, &Goal::Method(method), &mut Vec::new())
            && best.as_ref().is_none_or(|(route, _)| loads.len() < route.loads.len())
        {
            best = Some((Route { part: part as u32, loads: loads.into() }, slot));
        }
    }
    best
}

/// The slot that `route` and `slot` reach on a reference to the `any(..)`
/// type `object`: the trait of the reference's vtable `route.part`, then
/// the supertrait at each slot `route.loads` names, then `slot` of that
/// trait's vtable. `None` when a step names no such vtable or slot. Every
/// concrete vtable for a trait has the slots of its `shape`, so what this
/// finds is what each one holds.
pub fn follow(db: &mut Db, object: TyId, route: &Route, slot: u32) -> Option<Slot> {
    let TyKind::Any(traits) = db.types.kind(object) else { return None };
    let part = usize::try_from(route.part).ok()?;
    if part >= traits.len() {
        return None;
    }
    let mut trait_ref = db.types.trait_ref(db.types.at(traits, part));
    for &load in route.loads.iter() {
        let slots = shape(db, object, trait_ref).slots;
        match slots.get(usize::try_from(load).ok()?) {
            Some(Slot::Super(sup)) => trait_ref = *sup,
            _ => return None,
        }
    }
    shape(db, object, trait_ref)
        .slots
        .get(usize::try_from(slot).ok()?)
        .cloned()
}

/// The route to each vtable a reference to `to` carries, from a reference
/// to `from`; `None` when the two are not both `any(..)`, or a wanted
/// trait is not reached. An upcast the checker allows wants only traits
/// that `from`'s traits are or require (`sema::coerce::upcast`), and
/// `vtable::shape` serves or reaches every trait a trait requires, so each
/// is reached; the verifier checks it of every body (`mir::verify`).
pub fn upcast_routes(db: &mut Db, from: TyId, to: TyId) -> Option<Vec<Route>> {
    let (TyKind::Any(have), TyKind::Any(wanted)) = (db.types.kind(from), db.types.kind(to)) else {
        return None;
    };
    // Every vtable starts with the header the bare `any` needs.
    if wanted.is_empty() {
        return Some(vec![Route { part: 0, loads: Box::new([]) }]);
    }
    (0..wanted.len())
        .map(|w| {
            let want = db.types.trait_ref(db.types.at(wanted, w));
            let mut best: Option<Route> = None;
            for part in 0..have.len() {
                let trait_ref = db.types.trait_ref(db.types.at(have, part));
                if let Some((loads, _)) = search(db, from, trait_ref, &Goal::Trait(want), &mut Vec::new())
                    && best.as_ref().is_none_or(|route| loads.len() < route.loads.len())
                {
                    best = Some(Route { part: part as u32, loads: loads.into() });
                }
            }
            best
        })
        .collect()
}

/// The supertrait slots to load from a vtable for `trait_ref` to reach
/// one that has `goal`, fewest first, and the slot of the method for a
/// method goal; `None` when it cannot be reached. `visiting` holds the
/// traits on the way here, so cycles end.
fn search(
    db: &mut Db,
    self_ty: TyId,
    trait_ref: TraitRef,
    goal: &Goal,
    visiting: &mut Vec<DefId>,
) -> Option<(Vec<u32>, u32)> {
    crate::stack::deep(|| {
        let shape = shape(db, self_ty, trait_ref);
        match goal {
            Goal::Method(method) => {
                let found = shape
                    .slots
                    .iter()
                    .position(|slot| matches!(slot, Slot::Method { method: m, .. } if m == method));
                if let Some(slot) = found {
                    return Some((Vec::new(), slot as u32));
                }
            }
            Goal::Trait(want) => {
                if shape.serves.contains(want) {
                    return Some((Vec::new(), 0));
                }
            }
        }
        visiting.push(trait_ref.def);
        let mut best: Option<(Vec<u32>, u32)> = None;
        for (index, slot) in shape.slots.iter().enumerate() {
            let Slot::Super(sup) = slot else { continue };
            if visiting.contains(&sup.def) {
                continue;
            }
            if let Some((mut loads, found)) = search(db, self_ty, *sup, goal, visiting)
                && best
                    .as_ref()
                    .is_none_or(|(shortest, _)| (loads.len() + 1) < shortest.len())
            {
                loads.insert(0, index as u32);
                best = Some((loads, found));
            }
        }
        visiting.pop();
        best
    })
}

/// The body of the trait method instance `id` of `def` when its `Self` is
/// an `any(..)`: the method, called through the object's vtable with the
/// same arguments. `None` for any other instance.
pub fn dispatch_body(db: &mut Db, id: InstanceId, def: DefId) -> Option<Body> {
    let trait_def = db.def(def).parent.filter(|&p| db.def(p).kind == DefKind::Trait)?;
    let instance = db.instances.get(id);
    let subst = instance::subst(db, &instance);
    let Some(Arg::Ty(object)) = subst.get(GenericId { owner: trait_def, index: GenericId::SELF }) else {
        return None;
    };
    if !matches!(db.types.kind(object), TyKind::Any(_)) {
        return None;
    }
    let (params, ret) = instance::signature(db, id);
    let Some((route, slot)) = method_route(db, object, def) else {
        let at = instance::item_at(db, Item::Def(def));
        let what = "a trait method on an `any` that implements its trait has no slot";
        let reported = db.internal_error(Diagnostic::internal(at, what));
        return Some(Body::broken(db, id, reported));
    };
    let mut body = Body::new(Lowering::Instance(id), &params, ret);
    let receiver = Operand::Copy(Place::local(Local::new(1)));
    let rest: Box<[Operand]> = (2..=params.len())
        .map(|index| Operand::Move(Place::local(Local::new(index))))
        .collect();
    let callee = Callee::Dynamic { route, slot, object: receiver };
    let call = Stmt::Assign(Place::local(Local::RETURN), Rvalue::Call(callee, rest));
    body.blocks.push(Block {
        stmts: vec![call],
        spans: vec![Default::default()],
        term: Terminator::Return,
        term_span: Default::default(),
    });
    Some(body)
}
