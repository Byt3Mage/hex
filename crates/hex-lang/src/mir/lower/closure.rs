//! Closures. A closure value is a struct of the values it captures, in the
//! order name resolution lists them, each copied or moved by its type.
//! Its body is an instance of its own, lowered from the same AST and
//! tables as the function that holds it. The body takes a reference to
//! the closure value first, and each captured local is read through it:
//! the `i`th captured local is `(*_1).i`.

use super::Lowerer;
use crate::{
    mir::body::Body,
    mir::{
        body::Local,
        operand::{Const, Operand},
        place::{Place, Proj},
        stmt::{Rvalue, Terminator},
    },
    syntax::ast::*,
};

impl Lowerer<'_> {
    /// A closure expression: the closure value, holding its captures.
    pub(super) fn closure_into(&mut self, dest: &Place, expr: ExprId) {
        let ty = self.ty(expr);
        let captures = self.res.captures.get(&expr).cloned().unwrap_or_default();
        let mut values: Vec<Operand> = Vec::with_capacity(captures.len());
        for local in captures {
            // The item of an unrolled `comptime for` is static data, read
            // where it is named; the closure holds a copy all the same, so
            // its layout does not depend on where it was made.
            if let Some(item) = self.typed.item(self.frame, local) {
                values.push(Operand::Const(Const::Static(item)));
                continue;
            }
            let place = self.local(local);
            let local_ty = self.place_ty(&place);
            values.push(self.read(place, local_ty));
        }
        self.b.assign(dest.clone(), Rvalue::Aggregate(ty, values.into()));
    }

    /// The body of the closure expression `expr`.
    pub(super) fn closure_body(mut self, expr: ExprId) -> Body {
        let parsed = self.parsed.clone();
        let ExprKind::Closure { params, body, .. } = &parsed.ast[expr].kind else {
            unreachable!("a closure instance names a closure expression")
        };
        let env = Place::local(self.b.body.arg(0)).project(Proj::Deref);
        let captures = self.res.captures.get(&expr).cloned().unwrap_or_default();
        for (index, local) in captures.into_iter().enumerate() {
            if let Some(frame) = self.typed.local_frame(self.frame, local) {
                self.locals
                    .insert((frame, local), env.project(Proj::Field(index as u32)));
            }
        }
        for (index, param) in params.iter().enumerate() {
            let arg = self.b.body.arg(index + 1);
            self.bind_param(param.pat, arg);
        }
        self.b.span = parsed.ast[*body].span;
        self.expr_into(&Place::local(Local::RETURN), *body);
        self.b.terminate(Terminator::Return);
        self.b.finish()
    }
}
