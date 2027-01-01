//! Calls inside types (spec 5.5, 7.6.11): of a function that gives a type, as `Pair(T)`
//! does in a field, or a value, as `sizeof(T)` does in `[u8; sizeof(T)]`. A constant of
//! a trait, as `T::N`, is like one.
//!
//! A call is kept as it is written while an argument is not known. Two are the same when
//! they are of one function and have the same arguments, so nothing has to look inside a
//! function to compare types. It is run once all arguments are known, once for each set
//! of them, whatever origins they have (`types::given`).

use hex_syntax::{
    ast::ItemKind,
    fx::{HashMap, HashSet},
    list::List,
    span::Span,
};

use super::{
    TypeErrorKind,
    items::ConstKind,
    lower::op_of,
    subst::{param_value, report_failed},
    traits::{self, Env},
    ty::{Arg, Bounds, TyId, TyKind, ValueId},
    value::{Atom, Call, Place, Value},
    values,
};
use crate::{
    bodies::{
        self,
        tree::{Body, Coercion, Expr, FnRef, Kind, Node},
    },
    db::Db,
    diagnostics::{Diagnostic, Reported},
    eval::DataId,
    made::Known,
    mir::instance::Code,
    resolve::{DefId, DefKind},
};

impl Db {
    /// The type that `call` gives, whose arguments are all known. Each origin in it is one that
    /// is in the arguments, or `'static` (spec 10.15.11).
    pub(crate) fn called_ty(&mut self, at: impl Into<Site>, call: Call) -> TyId {
        let depth = self.calls.depth + 1;
        let mut given = Vec::new();
        let args = self.types.give(call.args, depth, &mut given);
        let asked = Call { args, ..call };
        let ty = match self.calls.tys.get(&asked) {
            Some(&known) => known,
            None => {
                self.calls.depth = depth;
                let ty = self.compute_ty(at.into(), asked);
                self.calls.depth = depth - 1;
                self.calls.tys.insert(asked, ty);
                ty
            }
        };
        let ty = self.types.taken(ty, depth, &given);
        // Code that runs carries them in the types that it works with, so they may come in with these.
        debug_assert!(
            (depth > 1) || !self.types.has_given(Arg::Ty(ty)) || self.carries_given(call.args),
            "an origin has left its call"
        );
        ty
    }

    fn carries_given(&self, args: List<Arg>) -> bool {
        self.types.list(args).iter().any(|&arg| self.types.has_given(arg))
    }

    /// The type that `of` gives, which was made in `around` for the code of a type there. That
    /// may name the origin parameters of `around`, as it may those of a function.
    pub(crate) fn computed_ty(&mut self, of: FnRef, around: DefId) -> Option<TyId> {
        let own = self.member_args(around);
        let mut args = self.types.list(of.args).to_vec();
        for (arg, &own) in args.iter_mut().zip(self.types.list(own)) {
            if let Arg::Origin(_) = arg {
                *arg = own;
            }
        }
        let args = self.types.list_of(&args);
        let depth = self.calls.depth + 1;
        let mut given = Vec::new();
        let args = self.types.give(args, depth, &mut given);
        self.calls.depth = depth;
        let data = self.value_of(Code::Fn(FnRef { args, ..of }));
        self.calls.depth = depth - 1;
        let ty = self.type_at(data?.into());
        Some(self.types.taken(ty, depth, &given))
    }

    fn compute_ty(&mut self, at: Site, call: Call) -> TyId {
        let data = match self.run_call(at, call) {
            Ok(data) => data,
            Err(reported) => return self.types.error(reported),
        };
        let ty = self.type_at(data.into());
        let bounds = self.bounds_of_call(None, call);
        // What the function says of its types holds for each (spec 7.6.10).
        let kind = match (traits::unsatisfied(self, None, bounds, ty), self.types.settled(ty)) {
            (None, Some(ty)) => return ty,
            (Some(unmet), _) => TypeErrorKind::ValueBound {
                ty: self.show(ty),
                bound: unmet,
                name: self.show_call(call),
            },
            (None, None) => TypeErrorKind::NoOriginGiven { ty: self.show(ty), name: self.show_call(call) },
        };
        let (file, span) = (self.def(call.def).file, self.def_span(call.def));
        let reported = self.late(Diagnostic::ty(file, span, kind));
        let Place(file, span) = self.place_at(at);
        let what = self.show_call(call);
        self.note(file, span, format!("this needs `{what}`"));
        self.types.error(reported)
    }

    /// The value that `call` gives, whose arguments are all known. `None` when it has an
    /// error, which is reported.
    pub(crate) fn called_value(&mut self, at: impl Into<Site>, call: Call) -> Option<Value> {
        let data = self.run_call(at.into(), call).ok()?;
        let ty = self.result_of_call(call);
        match values::kind_of(self, ty) {
            Some(_) => self.known_at(data.into(), ty).map(Value::constant),
            None => self.same_data(data, ty).map(Value::data),
        }
    }

    /// `value` with what each call in it gives whose arguments are all known. Without
    /// `env`, that is all but those with parameters.
    pub(crate) fn with_calls_run(&mut self, env: Env, value: ValueId) -> ValueId {
        if !self.types.has_calls(Arg::Value(value)) {
            return value;
        }
        let own = self.types.value(value).clone();
        let mut given: Vec<(Call, Value)> = Vec::new();
        own.each_atom(&mut |atom| {
            if let Atom::Call(call) = *atom
                && (self.types.are_known(call.args) || (env.is_none() && self.types.are_closed(call.args)))
                && let Some(value) = self.called_value(env, call)
            {
                given.push((call, value));
            }
        });
        let at = self.place_of(env);
        let run = own.map(at, &mut |atom| match atom {
            Atom::Call(call) => given
                .iter()
                .find(|(own, _)| own == call)
                .map(|(_, value)| value.clone()),
            _ => None,
        });
        match run {
            Ok(run) => self.types.intern_value(run),
            Err(failed) => {
                report_failed(self, failed);
                value
            }
        }
    }

    /// What `of`, a value that depends on parameters, is in a type. One that is written as
    /// what a type may hold is that, so a name for `count(T)` and `count(T)` are the same.
    /// Any other is the same only as itself, as if a function with those parameters gave it.
    pub(crate) fn open_arg(&mut self, of: FnRef) -> Arg {
        let body = self.body(of.def);
        if let Some(root) = body.root
            && let Some(arg) = self.arg_of(&body, root)
        {
            let subst = self.member_subst(of.def, of.args);
            return subst.arg(self, None, arg);
        }
        let ty = self.types.erase(body.ret);
        let call = Call { def: of.def, args: of.args };
        self.call_arg(call, ty)
    }

    /// Whether a type may hold a call of the function `def` (spec 7.6.11).
    pub(crate) fn may_be_in_type(&mut self, def: DefId) -> bool {
        let Some((_, ItemKind::Fn(decl))) = self.decl(def) else { return false };
        // The compiler works out the others itself, or they are not in the program.
        let has_code = decl.body.is_some() || self.attr_name(def, "intrinsic").is_some();
        has_code && !decl.quals.is_unsafe && self.impl_or_trait(def).is_none()
    }

    /// `call`, which gives a value of the type `ty`, in a type.
    fn call_arg(&mut self, call: Call, ty: TyId) -> Arg {
        match self.types.kind(ty) {
            TyKind::Type(_) => {
                let Call { def, args } = call;
                Arg::Ty(self.types.intern(TyKind::Call { def, args }))
            }
            _ => Arg::Value(self.types.intern_value(Value::call(call))),
        }
    }

    /// `node` as an argument, when it is a type, or made of parameters, numbers, and calls
    /// as a value in a type is.
    fn arg_of(&mut self, body: &Body, node: Node) -> Option<Arg> {
        let Expr { ref kind, ty, span } = body.exprs[node.0 as usize];
        let is_number = |db: &mut Db, ty: TyId| values::kind_of(db, ty).is_some();
        match *kind {
            Kind::Type(ty) => Some(Arg::Ty(ty)),
            Kind::Generic(id) => Some(Arg::Value(param_value(&mut self.types, id))),
            Kind::Int(value) if is_number(self, ty) => {
                Some(Arg::Value(self.types.intern_value(Value::constant(value))))
            }
            Kind::Const(of) if self.types.list(of.args).iter().any(|&arg| self.types.has_params(arg)) => {
                Some(self.open_arg(of))
            }
            Kind::Comptime(node) | Kind::Coerce { how: Coercion::Constraint, value: node } => self.arg_of(body, node),
            Kind::Binary { op, lhs, rhs } if is_number(self, ty) => {
                let (Arg::Value(lhs), Arg::Value(rhs)) = (self.arg_of(body, lhs)?, self.arg_of(body, rhs)?) else {
                    return None;
                };
                let (lhs, rhs) = (self.types.value(lhs).clone(), self.types.value(rhs).clone());
                let at = Place(self.def(body.def).file, span);
                let value = Value::op(op_of(op)?, &lhs, &rhs, at).ok()?;
                Some(Arg::Value(self.types.intern_value(value)))
            }
            Kind::Call { callee, ref args } if self.may_be_in_type(callee.def) => {
                let mut all = self.types.list(callee.args).to_vec();
                for &arg in args {
                    all.push(self.arg_of(body, arg)?);
                }
                let args = self.types.list_of(&all);
                let ty = self.types.erase(ty);
                Some(self.call_arg(Call { def: callee.def, args }, ty))
            }
            _ => None,
        }
    }

    /// The type of what `call` gives.
    pub(crate) fn result_of_call(&mut self, call: Call) -> TyId {
        let ty = match self.def(call.def).kind {
            DefKind::Fn => self.signature(call.def).ret,
            _ => match self.const_item(call.def).kind {
                ConstKind::Value { ty, .. } => ty,
                _ => self.types.intern(TyKind::Void),
            },
        };
        let (own, _) = self.split_call(call);
        let ty = self.member_subst(call.def, own).ty(self, None, ty);
        self.types.erase(ty)
    }

    /// What the function that `call` is of says of the types that it gives.
    pub(crate) fn bounds_of_call(&mut self, env: Env, call: Call) -> Bounds {
        let ret = match self.def(call.def).kind {
            DefKind::Fn => self.signature(call.def).ret,
            _ => self.result_of_call(call),
        };
        let TyKind::Type(bounds) = self.types.kind(ret) else { return Bounds::default() };
        let (own, _) = self.split_call(call);
        self.member_subst(call.def, own).bounds(self, env, bounds)
    }

    /// The arguments of `call` for the parameters that are known at compile time, and
    /// those for the others.
    fn split_call(&mut self, call: Call) -> (List<Arg>, Vec<Arg>) {
        let count = self.member_args(call.def).len();
        let args = self.types.list(call.args).to_vec();
        let (own, passed) = args.split_at(count);
        (self.types.list_of(own), passed.to_vec())
    }

    /// The data that `call` gives. It is that of a constant that has the call for a value.
    fn run_call(&mut self, at: Site, call: Call) -> Result<DataId, Reported> {
        let known = self.calls.made.get(&call).copied();
        let of = known.unwrap_or_else(|| {
            let of = self.make_call(at, call);
            self.calls.made.insert(call, of);
            of
        });
        if let Some(data) = self.value_of(Code::Fn(of)) {
            return Ok(data);
        }
        if known.is_none() && at.env.is_none() {
            self.calls.unplaced.insert(call);
        } else if at.env.is_some() && self.calls.unplaced.remove(&call) {
            let Place(file, span) = self.place_at(at);
            self.note(file, span, "this is computed here".to_string());
        }
        Err(self.late_reported().unwrap_or_else(|| {
            // The error is in the function, where it is reported.
            let what = self.show_call(call);
            let Place(file, span) = self.place_at(at);
            self.late(Diagnostic::ty(file, span, TypeErrorKind::NeedsFailed { what }))
        }))
    }

    fn make_call(&mut self, at: Site, call: Call) -> FnRef {
        let around = at.env.unwrap_or_else(|| self.package_items(Db::CORE).root);
        let Place(_, span) = self.place_at(at);
        let def = self.make_value(around, span);
        let ty = self.result_of_call(call);
        let mut body = bodies::empty(self, def);
        body.ret = ty;
        body.result = ty;
        let (own, passed) = self.split_call(call);
        let of = FnRef { def: call.def, args: own };
        let kind = match self.def(call.def).kind {
            DefKind::Fn => {
                let params = self.signature(call.def).params.clone();
                let mut args = Vec::with_capacity(passed.len());
                for (arg, param) in passed.into_iter().zip(params) {
                    let param = self.member_subst(call.def, own).ty(self, None, param);
                    let param = self.types.erase(param);
                    let kind = self.argument(def, span, param, arg);
                    body.exprs.push(Expr { kind, ty: param, span });
                    args.push(Node(body.exprs.len() as u32 - 1));
                }
                Kind::Call { callee: of, args }
            }
            _ => Kind::Const(of),
        };
        body.exprs.push(Expr { kind, ty, span });
        body.root = Some(Node(body.exprs.len() as u32 - 1));
        self.set_value(def, body);
        self.calls.of.insert(def, call);
        FnRef { def, args: List::EMPTY }
    }

    /// The argument `arg`, of the type `ty`, as a constant.
    fn argument(&mut self, of: DefId, span: Span, ty: TyId, arg: Arg) -> Kind {
        let value = match arg {
            Arg::Ty(ty) => return Kind::Type(ty),
            Arg::Value(value) => self.types.value(value).clone(),
            Arg::Origin(_) => unreachable!("an origin is no argument for a value"),
        };
        Kind::Const(match value.as_data() {
            Some(data) => self.constant_of(data),
            None => {
                let number = value.as_constant().expect("the arguments are known");
                self.make_known(of, span, ty, Known::Number(number))
            }
        })
    }

    /// The call that the constant `def` is made for, if it is.
    pub(crate) fn made_for(&self, def: DefId) -> Option<Call> {
        self.calls.of.get(&def).copied()
    }

    fn place_at(&mut self, at: Site) -> Place {
        let Place(file, span) = self.place_of(at.env);
        Place(file, at.span.unwrap_or(span))
    }
}

/// Where a call is asked for: in the declaration `env`, and there at `span`, or at its
/// name when that is not known.
#[derive(Clone, Copy)]
pub(crate) struct Site {
    pub env: Env,
    pub span: Option<Span>,
}

impl From<Env> for Site {
    fn from(env: Env) -> Site {
        Site { env, span: None }
    }
}

/// Every call in a type that was run.
#[derive(Default)]
pub(crate) struct Calls {
    made: HashMap<Call, FnRef>,
    /// The call that each such constant is made for.
    of: HashMap<DefId, Call>,
    /// Those with an error of which nothing says yet where they are asked for.
    unplaced: HashSet<Call>,
    /// The type that each gives.
    tys: HashMap<Call, TyId>,
    /// How many are run now, each inside the one before, to find a type.
    depth: u32,
}
