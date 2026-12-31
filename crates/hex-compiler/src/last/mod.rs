//! The last check of a program, over the instances that are about to be written by a
//! back end. By then everything is known: every type, every function that a call runs,
//! and every place where a value ends. So its rules are few, and it asks them of the
//! code itself, whatever the checks before it found.
//!
//! A program that comes here has no errors, so whatever is found is a mistake in the
//! compiler. The program is then not built, where it would have done something that no
//! rule of the language allows.
//!
//! - Every place holds a value when it is used (`values`).
//! - Every value is of the type that is asked for (`mir::verify`), and so is what a call
//!   gives to the function that it runs.
//! - The `comptime` blocks of every type that a value has were run.
//! - Only a `Copy` value is copied, everything meets its bounds, what every thread can
//!   reach is `Sync`, and a value is taken for one of another type only when the two have
//!   one size (`bounds`).
//!
//! Borrows are not among them: an instance has no origins.
//!
//! # Its own answers
//!
//! It shares no code with the checks that it is there to doubt, those of moves, of
//! `Copy`, and of the other marker traits, and nothing that they found out. An answer is
//! worked out here once more, in the plainest way for types that are known.

mod bounds;
#[cfg(test)]
mod tests;
mod values;

use hex_syntax::{list::List, span::Span};

pub use bounds::Asked;

use crate::{
    bodies::tree::FnRef,
    db::Db,
    mir::{
        LocalId, Operand, Step, Stmt,
        instance::{Code, Instance, Target},
        reach, verify,
    },
    resolve::DefKind,
    types::ty::{TyId, TyKind},
};

/// Something that is wrong with an instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Found {
    /// Where in the file of its declaration.
    pub span: Option<Span>,
    pub what: String,
}

/// What is wrong with `instance`, and with the code that computed what it has of constants
/// and statics.
pub fn check(db: &mut Db, instance: &Instance) -> Vec<Found> {
    let mut found = alone(db, instance);
    let is_computed = |db: &Db, code: Code| match code {
        Code::Fn(of) => matches!(db.def(of.def).kind, DefKind::Const | DefKind::Static),
        code => matches!(code, Code::Computed { .. }),
    };
    let mut waiting = used(db, instance);
    waiting.retain(|&code| is_computed(db, code));
    // All that such code runs ran in the compiler.
    while let Some(code) = waiting.pop() {
        if !db.asked.computed.insert(code) {
            continue;
        }
        let Some(instance) = db.instance(code) else { continue };
        for Found { what, .. } in alone(db, &instance) {
            let what = format!("{what}, in {}", db.show_code(code));
            found.push(Found { span: None, what });
        }
        waiting.extend(used(db, &instance));
    }
    found
}

/// What `instance` runs or refers to.
fn used(db: &mut Db, instance: &Instance) -> Vec<Code> {
    let mut used: Vec<Code> = reach::uses(db, instance).into_iter().map(|(code, _)| code).collect();
    for place in &instance.body().places {
        if let Step::Static(def) = place.step {
            used.push(Code::Fn(FnRef { def, args: List::EMPTY }));
        }
    }
    used
}

/// What is wrong with `instance` alone.
fn alone(db: &mut Db, instance: &Instance) -> Vec<Found> {
    let wrong = verify::verify(db, None, instance.body(), &instance.tables);
    let mut found: Vec<Found> = wrong.into_iter().map(|what| Found { span: None, what }).collect();
    // The others read the parts of the types, which are what they should be.
    if found.is_empty() {
        calls(db, instance, &mut found);
        for &ty in &instance.tables.tys {
            if db.waits_for_blocks(ty) {
                let what = format!("no `comptime` block of `{}` was run", db.show(ty));
                found.push(Found { span: None, what });
            }
        }
        found.extend(values::check(db, instance));
        let mut asked = std::mem::take(&mut db.asked);
        found.extend(bounds::check(db, instance, &mut asked));
        db.asked = asked;
    }
    found
}

/// Whether each function that `instance` calls takes what it is given, and gives what is
/// wanted.
fn calls(db: &mut Db, instance: &Instance, found: &mut Vec<Found>) {
    let (body, tables) = (instance.body(), &instance.tables);
    for (&stmt, &span) in body.stmts.iter().zip(&body.spans) {
        let Stmt::Call { to, callee, args } = stmt else { continue };
        let Target::Code(code) = instance.target(callee) else { continue };
        // One with an error is found where it is written.
        let Some(called) = db.instance(code) else { continue };
        let takes = |local: LocalId| called.tables[called.body()[local].ty];
        let given = body[args].iter().map(|&arg| match arg {
            Operand::Copy(place) | Operand::Move(place) => tables[body[place].ty],
            Operand::Const(constant) => tables[constant].ty,
        });
        let pairs = given
            .zip(called.body().param_ids().map(takes))
            .chain([(takes(LocalId::RESULT), tables[body[to].ty])]);
        let is_right =
            (body[args].len() == called.body().params) && pairs.into_iter().all(|(own, wanted)| fits(db, own, wanted));
        if !is_right {
            let what = format!("{} is called with values of other types", db.show_code(code));
            found.push(Found { span: Some(span), what });
        }
    }
}

/// Whether a `given` is what a function that takes a `wanted` is written for. The body of a
/// closure that takes the closure by `&` is called with a `&mut` too, which gives one, and a
/// pattern type has the methods of the type that it is on.
fn fits(db: &mut Db, given: TyId, wanted: TyId) -> bool {
    if verify::is_same(db, None, given, wanted) {
        return true;
    }
    let (given, wanted) = match (db.types.kind(given), db.types.kind(wanted)) {
        (TyKind::Ref { mutable, to: given, .. }, TyKind::Ref { mutable: false, to: wanted, .. }) => {
            if mutable && verify::is_same(db, None, given, wanted) {
                return true;
            }
            (given, wanted)
        }
        _ => (given, wanted),
    };
    (given != wanted) && (db.types.base(given) == db.types.base(wanted))
}
