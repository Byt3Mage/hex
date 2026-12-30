//! Where each local of a body lives: in registers, or in the own memory of its call. It says
//! nothing of the instructions that use them.
//!
//! A local lives in registers when it is a number or a pointer and no pointer is to it. All
//! others are in memory, and those that a pointer is to have a block there.

use hex_syntax::index::Idx;

use super::{code::Class, info::Info};
use crate::{
    db::Db,
    mir::{Body, LocalId, Part, PlaceId, Step, Stmt, Value},
    types::ty::TyId,
};

/// No local gets a register after this one. What is computed has those that are left.
const LAST: usize = 50_000;

#[derive(Clone, Copy, Debug)]
pub enum Home {
    /// It has no bytes, and no pointer is to it.
    Nothing,
    Registers(usize),
    Memory {
        at: u64,
        /// Its number among those that have a block.
        block: Option<u32>,
    },
}

pub struct Homes {
    pub locals: Vec<Home>,
    /// The locals that have a block
    pub blocks: Vec<LocalId>,
    /// How many registers they take, those of the result and the parameters among them.
    pub registers: usize,
    /// How much memory they take, in whole words.
    pub room: u64,
    /// Where the caller puts the result and each parameter: their registers and memory.
    pub given: Vec<(usize, u64)>,
    /// Where the memory of the parameters ends.
    pub given_end: u64,
}

/// The local that each place is a part of. `None` for one behind a pointer.
pub fn roots(body: &Body) -> Vec<Option<LocalId>> {
    let mut roots: Vec<Option<LocalId>> = Vec::with_capacity(body.places.len());
    for place in &body.places {
        let root = match (place.step, place.parent) {
            (Step::Local(local), _) => Some(local),
            (Step::Deref | Step::Static(_), _) | (_, None) => None,
            (_, Some(parent)) => roots[parent.index()],
        };
        roots.push(root);
    }
    roots
}

/// Where the locals of `body` go, whose types are `infos`. `type_of` gives that of a place.
pub fn homes(db: &mut Db, body: &Body, infos: &[&Info], type_of: impl Fn(PlaceId) -> TyId) -> Homes {
    let roots = roots(body);
    let mut is_pointed = vec![false; body.locals.len()];
    let mut point = |place: PlaceId| {
        if let Some(local) = roots[place.index()] {
            is_pointed[local.index()] = true;
        }
    };
    for stmt in &body.stmts {
        match *stmt {
            Stmt::Set {
                value: Value::Borrow { place, .. } | Value::Address { place, .. },
                ..
            } => point(place),
            Stmt::Drop(parts) => {
                for &part in &body[parts] {
                    if let Part::Value(place) = part
                        && db.drops(type_of(place))
                    {
                        point(place);
                    }
                }
            }
            _ => {}
        }
    }
    // The element is found through a pointer.
    for (index, place) in body.places.iter().enumerate() {
        if let Step::Index(_) | Step::Range { .. } = place.step {
            point(PlaceId::from_index(index));
        }
    }

    let mut homes = Homes {
        locals: Vec::with_capacity(infos.len()),
        blocks: Vec::new(),
        registers: 0,
        room: 0,
        given: Vec::with_capacity(body.params + 1),
        given_end: 0,
    };
    for info in &infos[..=body.params] {
        let class = Class::of(info);
        homes.given.push((homes.registers, homes.room));
        homes.registers += class.words();
        homes.room = homes.room.saturating_add(class.room() as u64);
    }
    homes.given_end = homes.room;
    for (index, info) in infos.iter().enumerate() {
        let class = Class::of(info);
        let given = homes.given.get(index).copied();
        let home = match class {
            Class::Nothing if !is_pointed[index] => Home::Nothing,
            Class::Number(_) | Class::Pair | Class::Triple
                if !is_pointed[index] && (given.is_some() || (homes.registers < LAST)) =>
            {
                Home::Registers(given.map_or_else(
                    || {
                        let first = homes.registers;
                        homes.registers += class.words();
                        first
                    },
                    |(first, _)| first,
                ))
            }
            _ => {
                let at = match (class, given) {
                    (Class::Memory(_), Some((_, at))) => at,
                    _ => {
                        let at = homes.room;
                        homes.room = at.saturating_add(info.size.next_multiple_of(8));
                        at
                    }
                };
                let block = is_pointed[index].then(|| {
                    homes.blocks.push(LocalId::from_index(index));
                    homes.blocks.len() as u32 - 1
                });
                Home::Memory { at, block }
            }
        };
        homes.locals.push(home);
    }
    homes
}
