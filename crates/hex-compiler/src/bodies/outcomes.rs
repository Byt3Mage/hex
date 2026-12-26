//! Optionals and results: `x!`, `try`, `catch`, and `errdefer` (spec 5.7.4,
//! 9.10, 9.13). `?T` and `T?E` are the unions `Option` and `Result` of `core`,
//! and these forms work on no other type.

use hex_syntax::{
    ast::{ExprId, PatId},
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Want,
    tree::{Kind, Node, PatNode},
};
use crate::{
    db::Db,
    resolve::DefId,
    types::ty::{Arg, Field, TyId, TyKind, Types},
};

/// One of the two unions, with its variants by index.
#[derive(Clone, Copy)]
struct Declared {
    def: DefId,
    success: u32,
    failure: u32,
}

/// The unions as `core` declares them. Each is `None` in a `core` without it.
#[derive(Clone, Copy)]
pub struct Outcomes {
    option: Option<Declared>,
    result: Option<Declared>,
}

/// What a `?T` or a `T?E` holds.
#[derive(Clone, Copy)]
pub struct Outcome {
    /// The type of the success value.
    pub value: TyId,
    /// The type of the error; `None` for a `?T`.
    pub error: Option<TyId>,
    /// The variants, by index.
    pub success: u32,
    pub failure: u32,
}

impl Outcomes {
    pub fn of(db: &mut Db) -> Outcomes {
        let declared = |db: &mut Db, name: &str, success: &str, failure: &str| {
            let def = db.core_def(name)?;
            let fields = db.fields(def);
            let variant = |name: &str| {
                let found = fields
                    .fields
                    .iter()
                    .position(|field| matches!(field.name, Field::Named(own) if db.text(own) == name));
                found.map(|index| index as u32)
            };
            Some(Declared {
                def,
                success: variant(success)?,
                failure: variant(failure)?,
            })
        };
        Outcomes {
            option: declared(db, "Option", "some", "none"),
            result: declared(db, "Result", "ok", "err"),
        }
    }

    /// What a type of this kind holds, when it is one of the two.
    pub fn get(&self, types: &Types, kind: TyKind) -> Option<Outcome> {
        let TyKind::Named { def, args } = kind else { return None };
        let mut declared = self.option.into_iter().chain(self.result);
        let declared = declared.find(|declared| declared.def == def)?;
        let arg = |index: usize| match types.list(args).get(index) {
            Some(&Arg::Ty(ty)) => Some(ty),
            _ => None,
        };
        Some(Outcome {
            value: arg(0)?,
            error: arg(1),
            success: declared.success,
            failure: declared.failure,
        })
    }
}

impl Checker<'_> {
    /// What `ty` holds, when it is a `?T` or a `T?E`.
    pub fn outcome(&self, ty: TyId) -> Option<Outcome> {
        self.outcomes.get(&self.db.types, self.kind(ty))
    }

    /// `?of`
    pub fn optional(&mut self, of: TyId) -> TyId {
        let Some(Declared { def, .. }) = self.outcomes.option else { return self.missing_union("Option") };
        let args = self.db.types.list_of(&[Arg::Ty(of)]);
        self.intern(TyKind::Named { def, args })
    }

    /// `of?error`
    fn result(&mut self, of: TyId, error: TyId) -> TyId {
        let Some(Declared { def, .. }) = self.outcomes.result else { return self.missing_union("Result") };
        let args = self.db.types.list_of(&[Arg::Ty(of), Arg::Ty(error)]);
        self.intern(TyKind::Named { def, args })
    }

    fn missing_union(&mut self, name: &str) -> TyId {
        self.error_ty(self.at, BodyErrorKind::MissingCore { name: name.to_string() })
    }

    /// The type of the success value of `ty`, or `ty` when it has none. What is
    /// written where a `?T` or a `T?E` is expected is most often a `T` (spec
    /// 9.6.4).
    pub fn success_of(&self, ty: TyId) -> TyId {
        self.shallow(self.outcome(ty).map_or(ty, |outcome| outcome.value))
    }

    /// `value`, and what its type holds. `Err` for one that is no `?T` or
    /// `T?E`, which is reported.
    fn outcome_value(&mut self, value: ExprId, span: Span) -> Result<(Node, Outcome), Node> {
        let at = self.span(value);
        let value = self.expr(value, Want::Nothing);
        let ty = self.known(self.body[value].ty, at);
        match self.outcome(ty) {
            Some(outcome) => Ok((value, outcome)),
            None if self.is_error(ty) => Err(self.node(Kind::Error, ty, span)),
            None => {
                let ty = self.show(ty);
                Err(self.fail(at, BodyErrorKind::NotAnOutcome { ty }))
            }
        }
    }

    /// `value!` (spec 9.10.1).
    pub fn unwrap(&mut self, value: ExprId, span: Span) -> Node {
        match self.outcome_value(value, span) {
            Ok((value, outcome)) => self.node(Kind::Unwrap(value), outcome.value, span),
            Err(failed) => failed,
        }
    }

    /// `try value` (spec 9.13.2).
    pub fn try_value(&mut self, value: ExprId, span: Span) -> Node {
        let (value, from) = match self.outcome_value(value, span) {
            Ok(found) => found,
            Err(failed) => return failed,
        };
        let ret = match self.around.last().map(|around| around.ret) {
            Some(Some(ret)) => ret,
            Some(None) => return self.fail(span, BodyErrorKind::LeavesDefer { what: "try" }),
            None => return self.fail(span, BodyErrorKind::TryOutside),
        };
        if matches!(self.kind(ret), TyKind::Var { .. }) {
            // The result of a closure, which this is the first to tell of.
            let of = self.fresh();
            let own = match from.error {
                Some(error) => self.result(of, error),
                None => self.optional(of),
            };
            self.unify(ret, own);
        }
        if self.is_error(ret) {
            return self.node(Kind::Error, from.value, span);
        }
        let to = self.outcome(ret);
        let failure = match (to, from.error) {
            (Some(to), None) if to.error.is_none() => Kind::Union { variant: to.failure, payload: None },
            (Some(to), Some(error)) if let Some(into) = to.error => {
                let error = self.node(Kind::Failure(value), error, span);
                let payload = self.coerce(error, into);
                Kind::Union { variant: to.failure, payload: Some(payload) }
            }
            _ => {
                let kind = BodyErrorKind::TryReturn {
                    ty: self.show(self.body[value].ty),
                    ret: self.show(ret),
                    needs: if from.error.is_some() { "T?E" } else { "?T" },
                };
                return self.fail(span, kind);
            }
        };
        let failure = self.node(failure, ret, span);
        self.node(Kind::Try { value, failure }, from.value, span)
    }

    /// `value catch |binding| handler` (spec 9.13.3).
    pub fn catch(&mut self, value: ExprId, binding: Option<PatId>, handler: ExprId, want: Want, span: Span) -> Node {
        let found = self.outcome_value(value, span);
        let (output, error) = match found {
            Ok((value, outcome)) => {
                let error = match (outcome.error, binding) {
                    (Some(error), _) => error,
                    (None, None) => self.void(),
                    (None, Some(binding)) => {
                        let ty = self.show(self.body[value].ty);
                        self.error_ty(self.parsed.ast[binding].span, BodyErrorKind::NothingToBind { ty })
                    }
                };
                (outcome.value, error)
            }
            Err(failed) => (self.body[failed].ty, self.body[failed].ty),
        };
        let binding = binding.map(|binding| {
            let pat = self.pattern(binding, error);
            self.after.irrefutable.push(pat);
            pat
        });
        let handler = match self.kind(output) {
            // What is expected of the whole tells more than its own type does.
            TyKind::Var { .. } => {
                let handler = self.expr(handler, want.hint());
                self.coerce(handler, output)
            }
            _ => self.expr(handler, Want::To(output)),
        };
        match found {
            Ok((value, _)) => self.node(Kind::Catch { value, binding, handler }, output, span),
            Err(failed) => failed,
        }
    }

    /// What an `errdefer` in a function that returns `ret` needs, and what it
    /// binds (spec 10.7.11, 10.7.13).
    pub fn errdefer(&mut self, ret: Option<TyId>, binding: Option<PatId>, span: Span) -> Option<PatNode> {
        let ret = match ret {
            Some(ret) => self.known(ret, span),
            None => self.void(),
        };
        if self.outcome(ret).is_none() && !self.is_error(ret) {
            let ty = self.show(ret);
            self.error(span, BodyErrorKind::ErrdeferNeedsFailure { ty });
        }
        let ty = self.reference(false, ret);
        let pat = self.pattern(binding?, ty);
        self.after.irrefutable.push(pat);
        Some(pat)
    }
}
