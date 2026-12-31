//! The children of an expression, in source order, for passes that walk the
//! whole tree without scoping rules of their own, such as collecting the
//! items declared in blocks. A pass with per-construct rules, such as name
//! resolution of bodies, matches on `ExprKind` itself instead.
//!
//! Blocks are reported whole rather than split into statements, because a
//! block is where walkers usually do their own work (item scopes, statement
//! order). Patterns are not reported: the expressions they hold are only
//! literals and paths. Origins name places and parameters, and hold no
//! expressions.
//!
//! # How to add an expression kind
//!
//! After adding the variant to `ExprKind`, add an arm to `for_each_child`
//! that reports every `ExprId` and `Block` the variant holds, in source
//! order. Walkers built on this function then cover it with no change.

use super::ast::*;

/// One child of an expression.
#[derive(Clone, Copy, Debug)]
pub enum Child<'a> {
    Expr(ExprId),
    Block(&'a Block),
}

/// Calls `f` with every direct child of `expr`, in source order.
pub fn for_each_child<'a>(ast: &'a Ast, expr: ExprId, mut f: impl FnMut(Child<'a>)) {
    match &ast[expr].kind {
        ExprKind::Lit(_)
        | ExprKind::Name(_)
        | ExprKind::SelfType
        | ExprKind::Variant(_)
        | ExprKind::Suffixed { .. }
        | ExprKind::Origin(_)
        | ExprKind::Continue { .. }
        | ExprKind::Error => {}
        ExprKind::Path { base, .. }
        | ExprKind::Field { base, .. }
        | ExprKind::OptField { base, .. }
        | ExprKind::Paren(base)
        | ExprKind::Spread(base)
        | ExprKind::Unary { operand: base, .. }
        | ExprKind::Ref { operand: base, .. } => f(Child::Expr(*base)),
        ExprKind::Instantiate { base, inferred } => {
            f(Child::Expr(*base));
            for &arg in ast.list(*inferred) {
                f(Child::Expr(arg));
            }
        }
        ExprKind::Call { callee, inferred, args } => {
            f(Child::Expr(*callee));
            for &arg in ast.list_or_empty(*inferred) {
                f(Child::Expr(arg));
            }
            for &arg in ast.list(*args) {
                f(Child::Expr(arg));
            }
        }
        ExprKind::Builtin { args, .. } | ExprKind::Macro { args, .. } | ExprKind::Array(args) => {
            for &arg in ast.list(*args) {
                f(Child::Expr(arg));
            }
        }
        ExprKind::Index { base: lhs, index: rhs }
        | ExprKind::ArrayType { elem: lhs, len: rhs }
        | ExprKind::ArrayRepeat { elem: lhs, len: rhs }
        | ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Result { ok: lhs, error: rhs }
        | ExprKind::Cast { expr: lhs, ty: rhs }
        | ExprKind::Catch { lhs, handler: rhs, .. }
        | ExprKind::Assign { lhs, rhs }
        | ExprKind::CompoundAssign { lhs, rhs, .. } => {
            f(Child::Expr(*lhs));
            f(Child::Expr(*rhs));
        }
        ExprKind::Is { lhs, set } => {
            f(Child::Expr(*lhs));
            for part in ast.list(*set) {
                part.exprs().for_each(|expr| f(Child::Expr(expr)));
            }
        }
        ExprKind::StructLit { ty, fields } => {
            opt(&mut f, *ty);
            for field in ast.list(*fields) {
                match field {
                    FieldInit::Named { value, .. } | FieldInit::Positional(value) => f(Child::Expr(*value)),
                    FieldInit::Default(_) => {}
                }
            }
        }
        ExprKind::Range { start, end, is_count: _, inclusive: _ } => {
            opt(&mut f, *start);
            opt(&mut f, *end);
        }
        ExprKind::Block(block) | ExprKind::Unsafe(block) | ExprKind::Loop { body: block, .. } => {
            f(Child::Block(block));
        }
        ExprKind::If { cond, then, otherwise } => {
            for &part in ast.list(*cond) {
                f(Child::Expr(cond_value(part)));
            }
            f(Child::Block(then));
            opt(&mut f, *otherwise);
        }
        ExprKind::Match { scrutinee, arms } => {
            f(Child::Expr(*scrutinee));
            for arm in ast.list(*arms) {
                opt(&mut f, arm.guard);
                f(Child::Expr(arm.body));
            }
        }
        ExprKind::While { cond, body, .. } => {
            for &part in ast.list(*cond) {
                f(Child::Expr(cond_value(part)));
            }
            f(Child::Block(body));
        }
        ExprKind::For { iter, body, .. } => {
            f(Child::Expr(*iter));
            f(Child::Block(body));
        }
        ExprKind::Break { value, .. } | ExprKind::Return(value) => opt(&mut f, *value),
        ExprKind::Closure { moves: _, params, ret, body } => {
            for param in ast.list(*params) {
                opt(&mut f, param.ty);
            }
            opt(&mut f, *ret);
            f(Child::Expr(*body));
        }
        ExprKind::FnType { call: _, quals: _, params, ret } => {
            for param in ast.list(*params) {
                f(Child::Expr(param.ty));
            }
            opt(&mut f, *ret);
        }
        ExprKind::StructType { fields } | ExprKind::UnionType { fields } => {
            for field in ast.list(*fields) {
                opt(&mut f, field.ty);
                opt(&mut f, field.value);
            }
        }
        ExprKind::TypeType { bounds } => {
            for &bound in ast.list_or_empty(*bounds) {
                f(Child::Expr(bound));
            }
        }
    }
}

/// Calls `f` with every expression that a statement of `block`, or its end, is made of, in
/// source order. The items declared in it are none of its code.
pub fn for_each_in_block(ast: &Ast, block: &Block, mut f: impl FnMut(ExprId)) {
    for &stmt in ast.list(block.stmts) {
        match ast[stmt].kind {
            StmtKind::Decl { ty, value, otherwise, .. } => {
                [ty, value, otherwise].into_iter().flatten().for_each(&mut f);
            }
            StmtKind::Comptime { ty, value, .. } => ty.into_iter().chain([value]).for_each(&mut f),
            StmtKind::Expr { expr, .. } | StmtKind::Defer { body: expr, .. } => f(expr),
            StmtKind::Asm(asm) => {
                for bind in ast.list(asm.binds) {
                    if let AsmValue::In(value) | AsmValue::Out(value) = bind.value {
                        f(value);
                    }
                }
            }
            StmtKind::Item(_) => {}
        }
    }
    block.tail.into_iter().for_each(f);
}

/// Reports `expr` as a child when it is present.
fn opt<'a>(f: &mut impl FnMut(Child<'a>), expr: Option<ExprId>) {
    if let Some(expr) = expr {
        f(Child::Expr(expr));
    }
}

/// The expression a part of a condition evaluates: the part itself, or the
/// value a binding matches.
fn cond_value(cond: Cond) -> ExprId {
    match cond {
        Cond::Expr(expr) | Cond::Bind { value: expr, .. } => expr,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{lexer::tokenize, parser::parse, symbol::Interner};

    /// The source text of each child of the body's tail expression.
    fn children(body: &str) -> Vec<String> {
        let src = format!("fn f() {{ {body} }}");
        let mut interner = Interner::new();
        let lexed = tokenize(&src, &mut interner).expect("small source");
        let out = parse(&src, lexed, &mut interner);
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        let ItemKind::Fn(decl) = &out.ast[out.ast.list(out.ast.root)[0]].kind else {
            panic!("not a function")
        };
        let tail = decl
            .body
            .as_ref()
            .and_then(|block| block.tail)
            .expect("tail expression");
        let mut found = Vec::new();
        for_each_child(&out.ast, tail, |child| {
            let span = match child {
                Child::Expr(expr) => out.ast[expr].span,
                Child::Block(block) => block.span,
            };
            found.push(span.text(&src).to_string());
        });
        found
    }

    #[test]
    fn children_in_source_order() {
        assert_eq!(children("f<T>(a, b)"), vec!["f", "T", "a", "b"]);
        assert_eq!(children("if v! := x { a } else { b }"), vec!["x", "{ a }", "{ b }"]);
        assert_eq!(children("while a, v! := x { b }"), vec!["a", "x", "{ b }"]);
        assert_eq!(children("S { a: 1, ... }"), vec!["S", "1"]);
        assert_eq!(children("match x { _ if g => y }"), vec!["x", "g", "y"]);
        assert_eq!(children("|a: int|: int { a }"), vec!["int", "int", "{ a }"]);
        assert_eq!(children("S { a: 1, b }"), vec!["S", "1", "b"]);
        assert_eq!(children("struct { a: int, b: T }"), vec!["int", "T"]);
        assert_eq!(children("for x in xs { y }"), vec!["xs", "{ y }"]);
        assert!(children("continue").is_empty());
    }
}
