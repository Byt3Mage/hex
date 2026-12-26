//! Places as the program names them, for messages.

use hex_syntax::index::Idx;

use super::{Body, LocalId, Owner, PlaceId, Step};
use crate::{
    bodies::tree::{Body as Tree, CaptureMode, Step as Path},
    db::Db,
    types::ty::{TyId, TyKind},
};

/// The local that `place` is in.
pub fn root(body: &Body, place: PlaceId) -> Option<LocalId> {
    let mut here = body[place];
    while let Some(parent) = here.parent {
        here = body[parent];
    }
    match here.step {
        Step::Local(local) => Some(local),
        _ => None,
    }
}

/// `place` of `body`, which is lowered from `tree`, as in `w.players`. `None` for
/// one in a value that has no name.
pub fn name(db: &Db, tree: &Tree, body: &Body, place: PlaceId) -> Option<String> {
    let mut steps = Vec::new();
    let mut tys = vec![body.tables[body[place].ty]];
    let mut part = place;
    while let Some(parent) = body[part].parent {
        steps.push(body[part].step);
        tys.push(body.tables[body[parent].ty]);
        part = parent;
    }
    steps.reverse();
    tys.reverse();
    let Step::Local(local) = body[part].step else { return None };
    of_steps(db, tree, body, local, &steps, &tys)
}

/// The same for the part of `local` at `steps`, with the type of the local and
/// after each step.
pub fn of_steps(db: &Db, tree: &Tree, body: &Body, local: LocalId, steps: &[Step], tys: &[TyId]) -> Option<String> {
    let (mut name, start) = match body[local].name {
        Some(name) => (db.text(name).to_string(), 0),
        // A capture, by the name of what is captured.
        None => captured(db, tree, body, local, steps)?,
    };
    for (index, &step) in steps.iter().enumerate().skip(start) {
        let ty = tys[index];
        match step {
            Step::Field(index) => name = format!("{name}.{}", db.show_part(ty, index)),
            Step::Payload(index) => name = format!("{name}.{}!", db.show_part(ty, index)),
            // A field or an index looks through a pointer.
            Step::Deref => {
                let is_last = (index + 1) == steps.len();
                if is_last || (steps[index + 1] == Step::Deref) {
                    name = format!("*{name}");
                }
            }
            Step::Index(local) => {
                let index = body[local].name.map_or("..", |name| db.text(name));
                name = format!("{name}[{index}]");
            }
            Step::FromStart(index) => name = format!("{name}[{index}]"),
            Step::Range { .. } | Step::FromEnd { .. } | Step::Middle { .. } => name = format!("{name}[..]"),
            Step::Local(_) | Step::Static(_) => return None,
        }
    }
    Some(name)
}

/// The name of what a closure captured, and how many of `steps`, from the
/// closure in `local` on, lead to it.
fn captured(db: &Db, tree: &Tree, body: &Body, local: LocalId, steps: &[Step]) -> Option<(String, usize)> {
    let Owner::Closure(id) = body.owner else { return None };
    if local.index() != 1 {
        return None;
    }
    let mut used = usize::from(steps.first() == Some(&Step::Deref));
    let &Step::Field(index) = steps.get(used)? else { return None };
    used += 1;
    let closure = tree.closures.iter().find(|closure| closure.id == id)?;
    let capture = closure.captures.get(index as usize)?;
    if !matches!(capture.mode, CaptureMode::Move) && (steps.get(used) == Some(&Step::Deref)) {
        used += 1;
    }
    let mut name = db.text(tree.locals[capture.local.index()].name.name).to_string();
    let mut ty = tree.locals[capture.local.index()].ty;
    for (index, step) in capture.path.iter().enumerate() {
        match *step {
            Path::Field(index) => {
                name = format!("{name}.{}", db.show_part(ty, index));
                let fields = match db.types.kind(ty) {
                    TyKind::Record { fields, .. } => db.types.list(fields).get(index as usize).map(|&(_, ty)| ty),
                    TyKind::Named { def, .. } => db.fields.done(def)?.fields.get(index as usize).map(|field| field.ty),
                    _ => None,
                };
                ty = fields?;
            }
            Path::Deref => {
                if let TyKind::Ref { to, .. } | TyKind::Own(to) = db.types.kind(ty) {
                    ty = to;
                }
                if (index + 1) == capture.path.len() {
                    name = format!("*{name}");
                }
            }
        }
    }
    Some((name, used))
}
