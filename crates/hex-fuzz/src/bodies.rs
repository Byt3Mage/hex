//! Broken MIR bodies, for checking that code generation never panics: a
//! verified body, changed in one place so that it breaks the invariants
//! code generation relies on, must be rejected by `mir::verify` or answered
//! with one internal error, and a changed body the verifier still passes
//! must compile without one.
//!
//! A change names only locals and blocks that exist. A local or block past
//! the body's is the verifier's to reject, and the stages before emission,
//! liveness and frame planning, index by them on that guarantee
//! (`mir::verify`: every place's base exists, every block jumps only to
//! blocks that exist).

use hex_lang::{
    db::Db,
    mir::{
        Body, Const, Local, Operand, Place, Proj, Rvalue, Stmt, Terminator,
        stmt::{BinOp, UnOp},
    },
    sema::{
        coerce::{Coercion, Pointee},
        tables::{casts::Cast, intrinsics},
        ty::{Prim, TyId},
    },
};

use crate::mutate::Rng;

const BINOPS: [BinOp; 16] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::Div,
    BinOp::Rem,
    BinOp::BitAnd,
    BinOp::BitOr,
    BinOp::BitXor,
    BinOp::Shl,
    BinOp::Shr,
    BinOp::Eq,
    BinOp::Ne,
    BinOp::Lt,
    BinOp::Le,
    BinOp::Gt,
    BinOp::Ge,
];

const UNOPS: [UnOp; 3] = [UnOp::Neg, UnOp::BitNot, UnOp::Not];

const CASTS: [Cast; 11] = [
    Cast::Identity,
    Cast::IntToInt,
    Cast::IntToFloat,
    Cast::FloatToInt,
    Cast::FloatToFloat,
    Cast::BoolToInt,
    Cast::CharToInt,
    Cast::ByteToChar,
    Cast::EnumToInt,
    Cast::RefToRaw,
    Cast::RawToRaw,
];

const POINTEES: [Pointee; 5] = [
    Pointee::Same,
    Pointee::ArrayToSlice,
    Pointee::Deref,
    Pointee::ToAny,
    Pointee::Upcast,
];

const PRIMS: [Prim; 7] = [
    Prim::I64,
    Prim::U8,
    Prim::I32,
    Prim::Bool,
    Prim::Char,
    Prim::F32,
    Prim::F64,
];

/// What a change may draw from: the body's own types, and a few others.
struct Pool {
    types: Vec<TyId>,
    locals: usize,
}

impl Pool {
    fn new(db: &mut Db, body: &Body) -> Pool {
        let mut types: Vec<TyId> = body.locals.iter().map(|decl| decl.ty).collect();
        types.extend(PRIMS.iter().map(|&prim| db.types.prim(prim)));
        Pool { types, locals: body.locals.len() }
    }

    fn ty(&self, rng: &mut Rng) -> TyId {
        *rng.pick(&self.types)
    }

    fn local(&self, rng: &mut Rng) -> Local {
        Local::new(rng.below(self.locals))
    }

    /// A place: a local, sometimes projected once.
    fn place(&self, rng: &mut Rng, body: &mut Body) -> Place {
        let place = Place::local(self.local(rng));
        match rng.below(3) {
            0 => {
                let proj = self.proj(rng);
                body.project(place, proj)
            }
            _ => place,
        }
    }

    /// A projection, of a field or variant past most types' few.
    fn proj(&self, rng: &mut Rng) -> Proj {
        match rng.below(5) {
            0 => Proj::Field(rng.below(6) as u32),
            1 => Proj::Payload(rng.below(4) as u32),
            2 => Proj::Deref,
            3 => Proj::Present,
            _ => Proj::Index(self.local(rng)),
        }
    }

    fn operand(&self, rng: &mut Rng, body: &mut Body) -> Operand {
        match rng.below(4) {
            0 => Operand::Const(Const::Scalar { ty: self.ty(rng), bits: rng.next() }),
            1 => Operand::Move(self.place(rng, body)),
            _ => Operand::Copy(self.place(rng, body)),
        }
    }

    fn operands(&self, rng: &mut Rng, body: &mut Body) -> Box<[Operand]> {
        (0..rng.below(4)).map(|_| self.operand(rng, body)).collect()
    }

    /// An rvalue of any kind, but a call, of things drawn at random.
    fn rvalue(&self, rng: &mut Rng, body: &mut Body) -> Rvalue {
        match rng.below(17) {
            0 => Rvalue::Use(self.operand(rng, body)),
            1 => Rvalue::Binary(*rng.pick(&BINOPS), self.operand(rng, body), self.operand(rng, body)),
            2 => Rvalue::Overflows(*rng.pick(&BINOPS), self.operand(rng, body), self.operand(rng, body)),
            3 => Rvalue::Unary(*rng.pick(&UNOPS), self.operand(rng, body)),
            4 => Rvalue::Cast(*rng.pick(&CASTS), self.operand(rng, body), self.ty(rng)),
            5 => {
                let coercion = match rng.below(5) {
                    0 => Coercion::Never,
                    1 => Coercion::WrapOptional,
                    2 => Coercion::ClosureToFn,
                    3 => Coercion::Bounds,
                    _ => Coercion::Ref {
                        to_shared: rng.below(2) == 0,
                        pointee: *rng.pick(&POINTEES),
                    },
                };
                Rvalue::Coerce(coercion, self.operand(rng, body), self.ty(rng))
            }
            6 => Rvalue::Ref {
                mutable: rng.below(2) == 0,
                place: self.place(rng, body),
            },
            7 => Rvalue::SubSlice {
                mutable: rng.below(2) == 0,
                place: self.place(rng, body),
                start: self.operand(rng, body),
                end: self.operand(rng, body),
            },
            8 => Rvalue::Aggregate(self.ty(rng), self.operands(rng, body)),
            9 => Rvalue::Variant {
                ty: self.ty(rng),
                index: rng.below(4) as u32,
                payload: self.operand(rng, body),
            },
            10 => Rvalue::Repeat(self.operand(rng, body), rng.below(5) as u64),
            11 => Rvalue::Null(self.ty(rng)),
            12 => Rvalue::IsPresent(self.place(rng, body)),
            13 => Rvalue::VariantIndex(self.place(rng, body)),
            14 => Rvalue::Len(self.place(rng, body)),
            15 => Rvalue::Intrinsic(*rng.pick(intrinsics::ALL), self.operands(rng, body)),
            _ => Rvalue::Abstract(self.operands(rng, body)),
        }
    }
}

/// Changes `body` in one place, describing the change; `None` when the
/// body has nothing the change chosen works on.
pub fn mutate(rng: &mut Rng, db: &mut Db, body: &mut Body) -> Option<String> {
    let pool = Pool::new(db, body);
    let assigns: Vec<(usize, usize)> = body
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(b, block)| {
            block
                .stmts
                .iter()
                .enumerate()
                .filter(|(_, stmt)| matches!(stmt, Stmt::Assign(..)))
                .map(move |(s, _)| (b, s))
        })
        .collect();
    match rng.below(6) {
        // A new value of any kind.
        0 | 1 => {
            let &(b, s) = pick(rng, &assigns)?;
            let value = pool.rvalue(rng, body);
            let described = format!("bb{b}[{s}] = {value:?}");
            let Stmt::Assign(_, old) = &mut body.blocks[b].stmts[s] else { return None };
            *old = value;
            Some(described)
        }
        // Another statement's value.
        2 => {
            let &(b, s) = pick(rng, &assigns)?;
            let &(from_b, from_s) = pick(rng, &assigns)?;
            let Stmt::Assign(_, value) = &body.blocks[from_b].stmts[from_s] else { return None };
            let value = value.clone();
            let described = format!("bb{b}[{s}] takes the value of bb{from_b}[{from_s}]: {value:?}");
            let Stmt::Assign(_, old) = &mut body.blocks[b].stmts[s] else { return None };
            *old = value;
            Some(described)
        }
        // A projection on the place assigned.
        3 => {
            let &(b, s) = pick(rng, &assigns)?;
            let proj = pool.proj(rng);
            let Stmt::Assign(place, _) = &body.blocks[b].stmts[s] else { return None };
            let projected = body.project(*place, proj);
            let Stmt::Assign(place, _) = &mut body.blocks[b].stmts[s] else { return None };
            *place = projected;
            Some(format!("bb{b}[{s}] assigns through {proj:?}"))
        }
        // Another place assigned.
        4 => {
            let &(b, s) = pick(rng, &assigns)?;
            let to = pool.place(rng, body);
            let Stmt::Assign(place, _) = &mut body.blocks[b].stmts[s] else { return None };
            *place = to;
            Some(format!("bb{b}[{s}] assigns {to:?}"))
        }
        // Another condition or switched value.
        _ => {
            let b = rng.below(body.blocks.len().max(1));
            let operand = pool.operand(rng, body);
            let block = body.blocks.get_mut(b)?;
            let checks: Vec<usize> = (0..block.stmts.len())
                .filter(|&s| matches!(block.stmts[s], Stmt::Check { .. }))
                .collect();
            if let Some(&s) = pick(rng, &checks) {
                let Stmt::Check { cond, .. } = &mut block.stmts[s] else { return None };
                *cond = operand.clone();
                return Some(format!("bb{b}[{s}] checks {operand:?}"));
            }
            match &mut block.term {
                Terminator::If { cond, .. } => *cond = operand.clone(),
                Terminator::Switch { value, .. } => *value = operand.clone(),
                _ => return None,
            }
            Some(format!("bb{b} branches on {operand:?}"))
        }
    }
}

fn pick<'a, T>(rng: &mut Rng, items: &'a [T]) -> Option<&'a T> {
    (!items.is_empty()).then(|| rng.pick(items))
}
