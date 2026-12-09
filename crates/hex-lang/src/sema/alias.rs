//! Transparent constants (spec 7.6). A constant with parameters, of type
//! `type`, whose value is a type expression stands for that type with its
//! arguments put in:
//!
//! ```text
//! const Map(K: type, V: type): type = HashMap(K, V, DefaultHasher);
//! ```
//!
//! The value is lowered once, here, with the constant's own parameters left
//! as `TyKind::Param`. Each use substitutes its arguments
//! (`Lower::const_call`), so generic code and inference see the type
//! itself and never a computation. Every other constant with parameters is
//! computed at compile time once its arguments are known.
//!
//! Whether a value is a type expression is decided from how it is written,
//! by `is_type_expr`. To make another form of type transparent, add its
//! expression kind there; `Lower::ty` must already accept it.

use super::{
    lower_ty::Lower,
    ty::{TyId, TyKind},
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind, DefResolution, Res},
    syntax::ast::*,
};

/// What a constant with parameters is to the types that use it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alias {
    /// Transparent: its value, in terms of its own parameters.
    Transparent(TyId),
    /// Computed at compile time for each set of arguments.
    Computed,
}

/// What the constant `def` is to its uses; see `Alias`.
pub fn alias(db: &mut Db, def: DefId) -> Alias {
    let found = db.item_kind(
        def,
        |kind| match kind {
            ItemKind::Const(decl) => Some(decl),
            _ => None,
        },
        "whether a constant is an alias is asked of something that is not one",
    );
    // An internal error, which stops the compile.
    let Ok((parsed, decl)) = found else { return Alias::Computed };
    let Some(value) = decl.value else { return Alias::Computed };
    let is_type = db
        .const_type(def)
        .is_some_and(|ty| matches!(db.types.kind(ty), TyKind::Type(_)));
    if decl.params.is_empty() || !is_type {
        return Alias::Computed;
    }
    let res = db.resolve_def(def);
    if !is_type_expr(db, &parsed.ast, &res, value) {
        return Alias::Computed;
    }
    // Errors in the value are reported when the constant's body is
    // checked. A constant used inside its own value is never transparent:
    // `is_type_expr` finds it still being worked out, so it is computed,
    // and computing it reports the cycle.
    Alias::Transparent(Lower::new(db, def).ty(value))
}

/// Whether `expr`, written in the definition resolved by `res`, is a type
/// expression: a primitive, a parameter, a named type applied to
/// arguments, a compound type built from type expressions, an associated
/// type, or a constant that is a type itself or transparent.
fn is_type_expr(db: &mut Db, ast: &Ast, res: &DefResolution, expr: ExprId) -> bool {
    crate::stack::deep(|| {
        match &ast[expr].kind {
            ExprKind::Paren(inner) => is_type_expr(db, ast, res, *inner),
            // A name of a type, a parameter or a constant; one that is a value
            // is reported where the value is checked.
            ExprKind::Name(_) | ExprKind::SelfType => true,
            // A type reached through modules, or an associated type.
            ExprKind::Path { .. } => true,
            ExprKind::Call { callee, inferred: None, args } => {
                let applied = match res.names.get(callee) {
                    Some(Res::Builtin(_)) => true,
                    Some(&Res::Def(callee)) => match db.def(callee).kind {
                        DefKind::Struct | DefKind::Union | DefKind::Enum | DefKind::Trait => true,
                        DefKind::Const => matches!(db.alias(callee), Some(Alias::Transparent(_))),
                        _ => false,
                    },
                    _ => false,
                };
                applied && ast.list(*args).iter().all(|&arg| is_type_arg(db, ast, res, arg))
            }
            ExprKind::Unary {
                op: UnOp::Ref | UnOp::RefMut | UnOp::RawPtr | UnOp::Optional,
                operand,
            } => is_type_expr(db, ast, res, *operand),
            ExprKind::Array(elems) if elems.len() == 1 => is_type_expr(db, ast, res, ast.list(*elems)[0]),
            ExprKind::ArrayRepeat { elem, len } => is_type_expr(db, ast, res, *elem) && is_value_expr(ast, *len),
            ExprKind::FnType { params, ret } => {
                ast.list(*params).iter().all(|&p| is_type_expr(db, ast, res, p))
                    && ret.is_none_or(|ret| is_type_expr(db, ast, res, ret))
            }
            ExprKind::StructType { fields } | ExprKind::UnionType { fields } => ast
                .list(*fields)
                .iter()
                .all(|field| field.ty.is_none_or(|ty| is_type_expr(db, ast, res, ty))),
            ExprKind::EnumType { backing, variants } => {
                backing.is_none_or(|b| is_type_expr(db, ast, res, b))
                    && ast
                        .list(*variants)
                        .iter()
                        .all(|v| v.value.is_none_or(|value| is_value_expr(ast, value)))
            }
            ExprKind::TypeType { bounds } => ast
                .list_or_empty(*bounds)
                .iter()
                .all(|&bound| is_type_expr(db, ast, res, bound)),
            _ => false,
        }
    })
}

/// Whether `arg`, an argument of a type, is a type expression or a value
/// written the way a type holds one (`is_value_expr`).
fn is_type_arg(db: &mut Db, ast: &Ast, res: &DefResolution, arg: ExprId) -> bool {
    is_value_expr(ast, arg) || is_type_expr(db, ast, res, arg)
}

/// Whether `expr` is a value written the way a type holds one: a number,
/// `bool` or `char` literal, a name, a path, or integer arithmetic on
/// those (see `Lower::value`).
fn is_value_expr(ast: &Ast, expr: ExprId) -> bool {
    crate::stack::deep(|| match &ast[expr].kind {
        ExprKind::Paren(inner) | ExprKind::Unary { op: UnOp::Neg, operand: inner } => is_value_expr(ast, *inner),
        ExprKind::Lit(Lit::Int(_) | Lit::Bool(_) | Lit::Char(_)) | ExprKind::Name(_) | ExprKind::Path { .. } => true,
        ExprKind::Binary { op, lhs, rhs } => {
            matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Rem
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::Shr
            ) && is_value_expr(ast, *lhs)
                && is_value_expr(ast, *rhs)
        }
        _ => false,
    })
}
