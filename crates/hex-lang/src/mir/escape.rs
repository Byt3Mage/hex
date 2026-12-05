//! Escape analysis: where each local of a body lives. A local whose
//! address is never taken lives in registers. One whose address is taken,
//! but cannot outlive the call, lives on the shadow stack. One whose
//! address may outlive the call lives on the heap, so no reference to it
//! ever dangles. The choice is invisible to the language.
//!
//! The analysis follows *addresses*. Each local may hold the addresses of
//! some locals: `&x` gives a value holding `x`'s address, and copying,
//! moving or building values carries the addresses inside them along. An
//! argument stands for whatever its caller passed, so each argument starts
//! out holding its own "address". An address *escapes* when it reaches:
//!
//! - the return place;
//! - a place behind a reference, which the caller or the heap can see;
//! - an argument the callee keeps: for a body, a parameter whose own
//!   address escapes in that body (`escaping_params`); for a `#[host]`
//!   function, which has no body, every argument; for an intrinsic,
//!   the positions `tables::intrinsic_stores` lists; for a call through a
//!   function value or a vtable, every argument.
//!
//! When a local's address escapes, every address it holds escapes too,
//! since they can be reached through it. The analysis repeats until nothing
//! new escapes. It does not follow the order of statements, so it can only
//! err towards the heap.

use std::rc::Rc;

use super::{
    body::{Body, Local},
    instance::{self, InstanceId},
    operand::Operand,
    place::{Base, Place, Proj},
    stmt::{Callee, Rvalue, Stmt, Terminator},
    tables::intrinsic_stores,
    types,
};
use crate::{
    db::Db,
    sema::{
        tables::intrinsics::Intrinsic,
        ty::{TyId, TyKind},
    },
};

/// Where a local lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Home {
    Register,
    /// The shadow stack, scanned by the collector as a root.
    Stack,
    Heap,
}

/// The home of each local of `body`.
pub fn placement(db: &mut Db, body: &Body) -> Vec<Home> {
    let flow = Flow::run(db, body);
    (0..body.locals.len())
        .map(|index| match (flow.borrowed[index], flow.escaped[index]) {
            (false, _) => Home::Register,
            (true, false) => Home::Stack,
            (true, true) => Home::Heap,
        })
        .collect()
}

/// For each parameter of the instance's body, whether what the caller
/// passed for it may be kept past the call. Computed by `Db::escaping_params`.
pub fn escaping_params(db: &mut Db, id: InstanceId) -> Rc<[bool]> {
    // The embedder writes a `#[host]` function, so it may keep anything.
    if let instance::Item::Def(def) = db.instances.get(id).item
        && db.def(def).kind == crate::resolve::DefKind::Fn
        && db.fn_sig(def).attrs.host
    {
        return assume_escaping(db, id);
    }
    let body = db.mir_body(id);
    let flow = Flow::run(db, &body);
    (0..body.arg_count)
        .map(|index| flow.escaped[body.arg(index).index()])
        .collect()
}

/// Every parameter kept: the answer for a body that calls itself, directly
/// or through others, before the answer is known, and for a `#[host]`
/// function.
pub fn assume_escaping(db: &mut Db, id: InstanceId) -> Rc<[bool]> {
    let count = instance::signature(db, id).0.len();
    vec![true; count].into()
}

struct Flow {
    /// For each local, the locals whose addresses it may hold.
    holds: Vec<Vec<Local>>,
    /// Locals whose address is taken.
    borrowed: Vec<bool>,
    /// Locals whose address escapes.
    escaped: Vec<bool>,
}

impl Flow {
    fn run(db: &mut Db, body: &Body) -> Flow {
        let count = body.locals.len();
        let mut flow = Flow {
            holds: vec![Vec::new(); count],
            borrowed: vec![false; count],
            escaped: vec![false; count],
        };
        for index in 0..body.arg_count {
            let arg = body.arg(index);
            flow.holds[arg.index()].push(arg);
        }
        let mut changed = true;
        while changed {
            changed = false;
            for block in &body.blocks {
                for stmt in &block.stmts {
                    if let Stmt::Assign(dest, value) = stmt {
                        let held = flow.rvalue(db, body, value, &mut changed);
                        let dest_ty = types::place_ty(db, body, dest).expect("lowered places are valid");
                        if holds_addresses(db, dest_ty) {
                            flow.store(body, dest, held, &mut changed);
                        }
                    }
                }
                if let Some(Terminator::Return) = block.term {
                    let returned = flow.holds[Local::RETURN.index()].clone();
                    flow.escape(&returned, &mut changed);
                }
            }
        }
        flow
    }

    /// The addresses `value` may hold, marking escapes its calls cause.
    fn rvalue(&mut self, db: &mut Db, body: &Body, value: &Rvalue, changed: &mut bool) -> Vec<Local> {
        match value {
            Rvalue::Ref { place, .. } | Rvalue::SubSlice { place, .. } => self.address(body, place, changed),
            Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(_, o, _) | Rvalue::Coerce(_, o, _) => {
                self.operand(db, body, o)
            }
            Rvalue::Repeat(o, _) | Rvalue::Variant { payload: o, .. } => self.operand(db, body, o),
            Rvalue::Aggregate(_, operands) => operands.iter().flat_map(|o| self.operand(db, body, o)).collect(),
            Rvalue::Call(callee, operands) => {
                let args: Vec<Vec<Local>> = operands.iter().map(|o| self.operand(db, body, o)).collect();
                let kept: Vec<bool> = match callee {
                    Callee::Fn(id) => db.escaping_params(*id).to_vec(),
                    Callee::Value(f) | Callee::Dynamic { object: f, .. } => {
                        let f = self.operand(db, body, f);
                        self.escape(&f, changed);
                        vec![true; args.len()]
                    }
                };
                for (held, keep) in args.iter().zip(kept) {
                    if keep {
                        self.escape(held, changed);
                    }
                }
                args.concat()
            }
            Rvalue::Intrinsic(which, operands) => {
                let args: Vec<Vec<Local>> = operands.iter().map(|o| self.operand(db, body, o)).collect();
                for &position in intrinsic_stores::stores(*which) {
                    if let Some(held) = args.get(position) {
                        self.escape(&held.clone(), changed);
                    }
                }
                args.concat()
            }
            Rvalue::Binary(..)
            | Rvalue::Overflows(..)
            | Rvalue::Null(_)
            | Rvalue::IsPresent(_)
            | Rvalue::VariantIndex(_)
            | Rvalue::Len(_) => Vec::new(),
        }
    }

    /// The addresses a reference to `place` holds: the place's own local
    /// when it is held by value there, or what the reference it is reached
    /// through holds.
    fn address(&mut self, body: &Body, place: &Place, changed: &mut bool) -> Vec<Local> {
        let Base::Local(local) = place.base else { return Vec::new() };
        match body.projs(*place).contains(&Proj::Deref) {
            true => self.holds[local.index()].clone(),
            false => {
                if !self.borrowed[local.index()] {
                    self.borrowed[local.index()] = true;
                    *changed = true;
                }
                vec![local]
            }
        }
    }

    /// The addresses a read of `operand` may give: none for a value whose
    /// type holds no references, and otherwise whatever its local holds.
    /// A value read through a reference is taken to hold what that
    /// reference's local holds.
    fn operand(&self, db: &mut Db, body: &Body, operand: &Operand) -> Vec<Local> {
        let Some(Place { base: Base::Local(local), .. }) = operand.place() else { return Vec::new() };
        let ty = types::operand_ty(db, body, operand).expect("lowered operands are valid");
        match holds_addresses(db, ty) {
            true => self.holds[local.index()].clone(),
            false => Vec::new(),
        }
    }

    /// Stores addresses into `dest`.
    fn store(&mut self, body: &Body, dest: &Place, held: Vec<Local>, changed: &mut bool) {
        match dest.base {
            Base::Local(local) if !body.projs(*dest).contains(&Proj::Deref) => {
                let slot = &mut self.holds[local.index()];
                for address in held {
                    if !slot.contains(&address) {
                        slot.push(address);
                        *changed = true;
                    }
                }
                if self.escaped[local.index()] {
                    let held = self.holds[local.index()].clone();
                    self.escape(&held, changed);
                }
            }
            _ => self.escape(&held, changed),
        }
    }

    /// Marks addresses as escaping, with everything they hold.
    fn escape(&mut self, addresses: &[Local], changed: &mut bool) {
        let mut pending: Vec<Local> = addresses.to_vec();
        while let Some(local) = pending.pop() {
            if self.escaped[local.index()] {
                continue;
            }
            self.escaped[local.index()] = true;
            *changed = true;
            pending.extend(self.holds[local.index()].iter().copied());
        }
    }
}

/// Whether a value of type `ty` can hold the address of a local: it is or
/// contains a reference or a raw pointer, directly or in a captured value.
/// A `vec` or `string` holds only the address of its heap buffer, and
/// anything stored there has already escaped.
fn holds_addresses(db: &mut Db, ty: TyId) -> bool {
    match db.types.kind(ty) {
        TyKind::Ref { .. } | TyKind::Raw(_) => true,
        TyKind::Optional(inner) | TyKind::Array(inner, _) | TyKind::Slice(inner) => holds_addresses(db, inner),
        TyKind::Named { def, .. }
            if matches!(db.adt(def).attrs.intrinsic, Some(Intrinsic::Vec | Intrinsic::String)) =>
        {
            false
        }
        TyKind::Named { .. } | TyKind::Record { .. } | TyKind::Closure { .. } => match types::fields(db, ty) {
            Some((fields, _)) => fields.into_iter().any(|field| holds_addresses(db, field)),
            None => false,
        },
        _ => false,
    }
}
