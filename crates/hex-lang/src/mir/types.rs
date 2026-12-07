//! The types of MIR's places and operands. Each projection is valid on
//! certain types only, and this file is the one place that says which:
//! `project` is used by `verify` to check bodies, and by lowering to give
//! temporaries their types.

use super::{
    body::Body,
    instance::{self, Item},
    operand::{Const, Operand},
    place::{Base, Place, Proj},
};
use crate::{
    db::Db,
    sema::{
        items::AdtKind,
        subst::Subst,
        ty::{List, Prim, TyId, TyKind},
    },
};

/// The field types of a struct, a tuple, a union or a closure (its
/// captured values), with the type's arguments filled in, and whether the
/// type is a union. `None` for any other type.
pub fn fields(db: &mut Db, ty: TyId) -> Option<(Vec<TyId>, bool)> {
    match db.types.kind(ty) {
        TyKind::Named { def, args } => {
            let (declared, union) = match &db.adt(def).kind {
                AdtKind::Struct(fields) => (fields.clone(), false),
                AdtKind::Union(fields) => (fields.clone(), true),
                AdtKind::Enum { .. } => return None,
            };
            let subst = Subst::of_params(&db.types, def, args);
            Some((declared.iter().map(|&(_, field)| subst.ty(db, field)).collect(), union))
        }
        TyKind::Record { union, fields } => {
            Some((db.types.list(fields).iter().map(|&(_, field)| field).collect(), union))
        }
        TyKind::Closure { captures, .. } => Some((db.types.list(captures).to_vec(), false)),
        _ => None,
    }
}

/// The type of field `index` of a struct, a tuple or a closure, or of
/// variant `index` of a union when `union`, with the type's arguments filled
/// in. `None` when there is no such field, or the type is a union and
/// `union` is not, or the reverse.
pub fn field(db: &mut Db, ty: TyId, index: usize, union: bool) -> Option<TyId> {
    match db.types.kind(ty) {
        TyKind::Named { def, args } => {
            let (declared, is_union) = match &db.adt(def).kind {
                AdtKind::Struct(fields) => (fields.get(index)?.1, false),
                AdtKind::Union(fields) => (fields.get(index)?.1, true),
                AdtKind::Enum { .. } => return None,
            };
            if is_union != union {
                return None;
            }
            Some(Subst::of_params(&db.types, def, args).ty(db, declared))
        }
        TyKind::Record { union: is_union, fields } => match is_union == union {
            true => db.types.list(fields).get(index).map(|&(_, field)| field),
            false => None,
        },
        TyKind::Closure { captures, .. } => match union {
            true => None,
            false => db.types.list(captures).get(index).copied(),
        },
        _ => None,
    }
}

/// The element type of an array or a slice.
pub fn element(db: &mut Db, ty: TyId) -> Option<TyId> {
    match db.types.kind(ty) {
        TyKind::Array(elem, _) | TyKind::Slice(elem) => Some(elem),
        _ => None,
    }
}

/// The type `proj` reaches from a value of type `ty`, or `None` when the
/// projection does not apply to that type.
pub fn project(db: &mut Db, ty: TyId, proj: Proj) -> Option<TyId> {
    match proj {
        Proj::Field(index) => field(db, ty, index as usize, false),
        Proj::Payload(index) => field(db, ty, index as usize, true),
        Proj::Deref => match db.types.kind(ty) {
            TyKind::Ref { to, .. } | TyKind::Raw(to) => Some(to),
            _ => None,
        },
        Proj::Index(_) => element(db, ty),
        Proj::Present => match db.types.kind(ty) {
            TyKind::Optional(inner) => Some(inner),
            _ => None,
        },
    }
}

/// The type of a place's base, or `None` for a local the body does not
/// have or a constant whose type is unknown.
pub fn base_ty(db: &mut Db, body: &Body, base: Base) -> Option<TyId> {
    match base {
        Base::Local(local) => body.locals.get(local.index()).map(|decl| decl.ty),
        Base::Const(id) => {
            let instance = db.instances.get(id);
            let Item::Def(def) = instance.item else { return None };
            let declared = db.const_type(def)?;
            let subst = instance::subst(db, &instance);
            Some(subst.ty(db, declared))
        }
    }
}

/// The type of a place, or `None` when its base or a projection is
/// invalid.
pub fn place_ty(db: &mut Db, body: &Body, place: &Place) -> Option<TyId> {
    let mut ty = base_ty(db, body, place.base)?;
    for &proj in body.projs(*place) {
        ty = project(db, ty, proj)?;
    }
    Some(ty)
}

pub fn const_ty(db: &mut Db, constant: &Const) -> TyId {
    match constant {
        Const::Scalar { ty, .. } => *ty,
        Const::Void => db.types.prim(Prim::Void),
        Const::Str(_) => {
            let str_ty = db.types.prim(Prim::Str);
            db.types.intern(TyKind::Ref { mutable: false, to: str_ty })
        }
        Const::Fn(id) => {
            let (params, ret) = instance::signature(db, *id);
            let params = db.types.intern_list(&params);
            db.types.intern(TyKind::Fn { params, ret })
        }
        Const::Type(_) => db.types.intern(TyKind::Type(List::EMPTY)),
        Const::Static(id) => db.statics.get(*id).ty,
        Const::TypeInfo { .. } => {
            let info = crate::reflect::type_info_ty(db);
            db.types.intern(TyKind::Ref { mutable: false, to: info })
        }
    }
}

pub fn operand_ty(db: &mut Db, body: &Body, operand: &Operand) -> Option<TyId> {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => place_ty(db, body, place),
        Operand::Const(constant) => Some(const_ty(db, constant)),
    }
}

/// The instances an rvalue calls directly or names as function values.
pub fn rvalue_instances(rvalue: &super::stmt::Rvalue) -> Vec<super::InstanceId> {
    use super::stmt::{Callee, Rvalue};
    let mut out = Vec::new();
    if let Rvalue::Call(Callee::Fn(id), _) = rvalue {
        out.push(*id);
    }
    for operand in rvalue_operands(rvalue) {
        if let Operand::Const(Const::Fn(id)) = operand {
            out.push(*id);
        }
    }
    out
}

/// Every instance a body calls directly or names as a function value, in
/// order of first appearance.
pub fn callees(body: &super::Body) -> Vec<super::InstanceId> {
    use super::stmt::{Callee, Rvalue, Stmt};
    let mut out = Vec::new();
    let mut add = |id| {
        if !out.contains(&id) {
            out.push(id);
        }
    };
    for block in &body.blocks {
        for stmt in &block.stmts {
            let Stmt::Assign(_, rvalue) = stmt else { continue };
            if let Rvalue::Call(Callee::Fn(id), _) = rvalue {
                add(*id);
            }
            for operand in rvalue_operands(rvalue) {
                if let Operand::Const(Const::Fn(id)) = operand {
                    add(*id);
                }
            }
        }
    }
    out
}

/// Every type a body takes the `TypeInfo` of, with its viewer, in order
/// of first appearance.
pub fn reflected(body: &super::Body) -> Vec<(TyId, crate::reflect::Viewer)> {
    use super::stmt::Stmt;
    let mut out = Vec::new();
    for block in &body.blocks {
        for stmt in &block.stmts {
            let Stmt::Assign(_, rvalue) = stmt else { continue };
            for operand in rvalue_operands(rvalue) {
                if let Operand::Const(Const::TypeInfo { ty, viewer }) = operand
                    && !out.contains(&(*ty, *viewer))
                {
                    out.push((*ty, *viewer));
                }
            }
        }
    }
    out
}

/// The operands an rvalue reads.
fn rvalue_operands(rvalue: &super::stmt::Rvalue) -> Vec<&Operand> {
    use super::stmt::Rvalue;
    match rvalue {
        Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(_, o, _) | Rvalue::Coerce(_, o, _) => vec![o],
        Rvalue::Binary(_, a, b) | Rvalue::Overflows(_, a, b) => vec![a, b],
        Rvalue::Aggregate(_, os) | Rvalue::Call(_, os) | Rvalue::Intrinsic(_, os) => os.iter().collect(),
        _ => Vec::new(),
    }
}
