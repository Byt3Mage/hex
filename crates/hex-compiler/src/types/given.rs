//! The origins of types that are values, as compile-time code has them (spec 10.15.1).
//!
//! The code never sees one, but it carries each along, so that a type which it makes of
//! others has theirs. Each origin that a type function is given is an `OriginPart::Given`
//! while its code runs, which says only where among the arguments it was. The code is so run
//! once for all origins, and what a call gives gets its own at the end (`Db::called_ty`).
//!
//! `'static` is one of them too. The arguments of a function are then told apart by origins
//! only when code carries those, and those of a function that runs in the program never are.

use hex_syntax::list::List;

use super::ty::{Arg, Fold, Origin, OriginPart, TyId, TyKind, Types, fold_kind, is_inner};

impl OriginPart {
    /// `'static`, as code carries it.
    pub const GIVEN_STATIC: OriginPart = OriginPart::Given { depth: 0, index: 0 };
}

impl Types {
    /// `ty` as a value: with the origins that are known in it, and the others erased.
    pub fn as_value(&mut self, ty: TyId) -> TyId {
        self.turned(ty, Turn::Value)
    }

    pub fn arg_as_value(&mut self, arg: Arg) -> Arg {
        Turned { types: self, inside: 0, turn: Turn::Value }.fold_arg(arg)
    }

    /// `args` as the code of a call has them, one inside `depth` - 1 others, with each origin
    /// in them added to `given`.
    pub fn give(&mut self, args: List<Arg>, depth: u32, given: &mut Vec<Origin>) -> List<Arg> {
        let mut out = self.list(args).to_vec();
        for arg in &mut out {
            let turn = Turn::Give { depth, given };
            *arg = Turned { types: self, inside: 0, turn }.fold_arg(*arg);
        }
        self.list_of(&out)
    }

    /// The type `ty` that such a call gave, with `given` back in place.
    pub fn taken(&mut self, ty: TyId, depth: u32, given: &[Origin]) -> TyId {
        self.turned(ty, Turn::Take { depth, given })
    }

    /// The type `ty` that code gave, as the rest of the compiler has it.
    pub fn from_value(&mut self, ty: TyId) -> TyId {
        self.taken(ty, 0, &[self.statics])
    }

    /// The type `ty` that code gave to be used in a declaration. `None` when a reference in it
    /// names no origin. A trait object that names none borrows nothing, as in a field (spec
    /// 10.8.5).
    pub fn settled(&mut self, ty: TyId) -> Option<TyId> {
        let mut is_whole = true;
        let ty = self.turned(ty, Turn::Settle { is_whole: &mut is_whole });
        is_whole.then_some(ty)
    }

    fn turned(&mut self, ty: TyId, turn: Turn) -> TyId {
        Turned { types: self, inside: 0, turn }.fold_ty(ty)
    }
}

enum Turn<'g> {
    Value,
    Give { depth: u32, given: &'g mut Vec<Origin> },
    Take { depth: u32, given: &'g [Origin] },
    Settle { is_whole: &'g mut bool },
}

struct Turned<'t, 'g> {
    types: &'t mut Types,
    /// The function types gone into so far.
    inside: u32,
    turn: Turn<'g>,
}

/// `part`, which belongs to no signature around it, moved `by` function types in.
fn moved(mut part: OriginPart, by: i32) -> OriginPart {
    if let OriginPart::Fresh { depth, param, .. } | OriginPart::Place { depth, param, .. } = &mut part
        && (*param != OriginPart::HEADER)
    {
        *depth = depth.wrapping_add_signed(by);
    }
    part
}

impl Fold for Turned<'_, '_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn enter(&mut self, by: i32) {
        self.inside = self.inside.wrapping_add_signed(by);
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        let changes = match self.turn {
            Turn::Value => self.types.has_origins(Arg::Ty(ty)),
            Turn::Give { .. } => self.types.has_origins(Arg::Ty(ty)) || self.types.has_slots(Arg::Ty(ty)),
            Turn::Take { .. } => self.types.has_given(Arg::Ty(ty)),
            Turn::Settle { .. } => self.types.has_slots(Arg::Ty(ty)),
        };
        if !changes {
            return ty;
        }
        let mut kind = self.types.kind(ty);
        if let Turn::Settle { .. } = self.turn {
            match &mut kind {
                TyKind::Any { origin, .. } if *origin == self.types.erased => *origin = self.types.statics,
                // What these hold beside their arguments, only the borrow check knows.
                TyKind::Closure { .. } | TyKind::Opaque { .. } => return ty,
                _ => {}
            }
        }
        let mut kind = fold_kind(self, kind);
        if let TyKind::Closure { args, .. } | TyKind::Opaque { args, .. } = &mut kind
            && let Some(carried) = self.types.carried(*args)
            && self.types.list(carried).contains(&Arg::Origin(self.types.erased))
        {
            // The borrow check finds them all when one is not known.
            *args = self.types.without_carried(*args);
        }
        self.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        let inside = self.inside;
        // What names a parameter of a function type around it is a part of that type.
        let (mut parts, others): (Vec<OriginPart>, Vec<OriginPart>) = self
            .types
            .list(origin)
            .iter()
            .partition(|&&part| is_inner(part, inside));
        if others.is_empty() {
            return origin;
        }
        match &mut self.turn {
            Turn::Value => {
                let is_known = |part: &OriginPart| {
                    matches!(
                        part,
                        OriginPart::Static | OriginPart::Generic(_) | OriginPart::Given { .. }
                    )
                };
                if !others.iter().all(is_known) {
                    if parts.is_empty() {
                        return self.types.erased;
                    }
                } else if others == [OriginPart::Static] {
                    parts.push(OriginPart::GIVEN_STATIC);
                } else {
                    parts.extend(others);
                }
            }
            Turn::Give { depth, given } => {
                let others = others.into_iter().map(|part| moved(part, -(inside as i32))).collect();
                given.push(self.types.origin(others));
                parts.push(OriginPart::Given { depth: *depth, index: given.len() as u32 - 1 });
            }
            Turn::Settle { is_whole } => {
                **is_whole &= origin != self.types.erased;
                return origin;
            }
            Turn::Take { depth, given } => {
                for part in others {
                    match part {
                        OriginPart::Given { depth: own, index } if own == *depth => {
                            let own = self.types.list(given[index as usize]).iter();
                            parts.extend(own.map(|&part| moved(part, inside as i32)));
                        }
                        part => parts.push(part),
                    }
                }
            }
        }
        self.types.origin(parts)
    }
}
