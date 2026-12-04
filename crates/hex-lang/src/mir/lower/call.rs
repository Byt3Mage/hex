//! Calls: `f(args)`, method calls `x.f(args)` and `x?.f(args)`, builtins
//! `@name(args)`, and functions used as values.
//!
//! The checker recorded what each call calls (`thir::Callee`). A function
//! becomes an instance with its generic arguments filled in; a trait
//! method is resolved to its impl now that the types are concrete
//! (`resolve`); an intrinsic becomes its MIR operation or an
//! `Rvalue::Intrinsic` (`tables::intrinsic_ops`); a value of function type
//! is called through `Callee::Value`; and a closure calls its own body
//! with a reference to the closure first.
//!
//! A method's receiver is passed as the checker decided (`Receiver`): as
//! it is, by reference, by `&mut`, or dereferenced. Any conversion the
//! checker recorded on the receiver applies to the value passed.

use super::{Lowerer, ops::Op};
use crate::{
    mir::{
        compare,
        instance::{Instance, Item},
        operand::{Const, Operand},
        place::{Place, Proj},
        resolve::{self, Resolved},
        stmt::{Callee, Rvalue},
        tables::intrinsic_ops::{self, IntrinsicOp},
    },
    reflect::Viewer,
    sema::{
        coerce::Coercion,
        tables::intrinsics::Intrinsic,
        thir::{Callee as ThirCallee, Receiver, Value},
        ty::{Arg, Prim, TyId, TyKind},
    },
    syntax::ast::*,
};

impl Lowerer<'_> {
    /// `callee(args)`.
    pub(super) fn call_into(&mut self, dest: &Place, expr: ExprId, callee: ExprId, args: &[ExprId]) {
        let parsed = self.parsed.clone();
        match parsed.ast[callee].kind {
            ExprKind::Field { base, .. } => return self.method_call_into(dest, expr, base, args, false),
            ExprKind::OptField { base, .. } => return self.method_call_into(dest, expr, base, args, true),
            _ => {}
        }
        let how = self.t().calls[&expr].clone();
        match how {
            ThirCallee::Value => self.value_call_into(dest, callee, args),
            ThirCallee::Trait { method, self_ty, ref trait_args, .. } if !self.is_item(callee) => {
                // A value whose type implements `Call`, such as a generic
                // parameter bounded by a function type: `Call::call(&f,
                // .{ args })`, or the function or closure itself when the
                // compiler implements `Call` for it.
                let self_ty = self.mono(self_ty);
                let resolved = self.trait_resolved(&how);
                match resolved {
                    Resolved::Builtin => self.value_call_into(dest, callee, args),
                    _ => {
                        let receiver = self.place(callee);
                        let receiver = compare::borrow(&mut self.b, self.db, receiver, self_ty);
                        let crate::sema::ty::Arg::Ty(tuple_ty) = self.mono_args(trait_args)[0] else {
                            unreachable!("`Call` takes its argument types as a tuple type")
                        };
                        let values = self.arguments(None, args);
                        let tuple = Operand::Move(self.b.temp_of(tuple_ty, Rvalue::Aggregate(tuple_ty, values.into())));
                        self.resolved_into(dest, resolved, vec![receiver, tuple], method);
                    }
                }
            }
            how => {
                // Comptime parameters are generic arguments of the instance,
                // not operands.
                let args = match &how {
                    ThirCallee::Fn { def, .. } => crate::sema::items::runtime_args(self.db, *def, args, 0),
                    _ => args.to_vec(),
                };
                let operands = self.arguments(None, &args);
                self.callee_into(dest, &how, operands);
            }
        }
    }

    /// Whether the callee expression names a function item, as opposed to
    /// a value that is called.
    fn is_item(&self, callee: ExprId) -> bool {
        matches!(self.t().values.get(&callee), Some(Value::Item(_)))
    }

    /// The operands of a call: the receiver, if any, then the arguments.
    fn arguments(&mut self, receiver: Option<Operand>, args: &[ExprId]) -> Vec<Operand> {
        let mut operands: Vec<Operand> = receiver.into_iter().collect();
        for &arg in args {
            operands.push(self.operand(arg));
        }
        operands
    }

    /// Calls the value `callee`, of function or closure type.
    fn value_call_into(&mut self, dest: &Place, callee: ExprId, args: &[ExprId]) {
        let ty = self.final_ty(callee);
        match self.db.types.kind(ty).clone() {
            TyKind::Closure { .. } => {
                let place = self.place(callee);
                let env = compare::borrow(&mut self.b, self.db, place, ty);
                let operands = self.arguments(Some(env), args);
                let body = self.closure_instance(ty);
                self.b
                    .assign(dest.clone(), Rvalue::Call(Callee::Fn(body), operands.into()));
            }
            // Calling borrows the callee, as `Call::call(f: &Self, ..)` does,
            // so even a callee whose declared type is a move-only `F` is
            // only read; a function value itself is always copyable.
            TyKind::Fn { .. } => {
                let function = match self.is_place(callee) && !self.t().coerced.contains_key(&callee) {
                    true => Operand::Copy(self.place(callee)),
                    false => self.operand(callee),
                };
                let operands = self.arguments(None, args);
                self.b
                    .assign(dest.clone(), Rvalue::Call(Callee::Value(function), operands.into()));
            }
            other => unreachable!("only functions and closures are called as values, not {other:?}"),
        }
    }

    /// The body instance of a closure of type `ty`, with the generic
    /// arguments of the function that holds it.
    pub(super) fn closure_instance(&mut self, ty: TyId) -> crate::mir::InstanceId {
        let TyKind::Closure { id, args, .. } = self.db.types.kind(ty).clone() else {
            unreachable!("a closure body belongs to a closure type")
        };
        self.db.instances.intern(Instance { item: Item::Closure(id), args })
    }

    /// Writes the result of calling `how` with `operands` to `dest`.
    fn callee_into(&mut self, dest: &Place, how: &ThirCallee, operands: Vec<Operand>) {
        match how {
            ThirCallee::Fn { def, args } => {
                let args = self.mono_args(args);
                let resolved = resolve::function(self.db, *def, args);
                self.resolved_into(dest, resolved, operands, *def);
            }
            ThirCallee::Trait { method, .. } => {
                let resolved = self.trait_resolved(how);
                self.resolved_into(dest, resolved, operands, *method);
            }
            ThirCallee::Intrinsic { which, args } => {
                let args = self.mono_args(args);
                self.intrinsic_into(dest, *which, &args, operands)
            }
            ThirCallee::Primitive | ThirCallee::Dynamic { .. } | ThirCallee::Value => {
                unreachable!("{how:?} is handled where the call is lowered")
            }
        }
    }

    /// The body a recorded trait-method call runs.
    fn trait_resolved(&mut self, how: &ThirCallee) -> Resolved {
        let ThirCallee::Trait { method, self_ty, trait_args, args } = how else {
            unreachable!("only trait calls are resolved")
        };
        let self_ty = self.mono(*self_ty);
        let (trait_args, args) = (self.mono_args(trait_args), self.mono_args(args));
        resolve::trait_method(self.db, *method, self_ty, &trait_args, &args)
    }

    /// Writes the result of a resolved call of `method` to `dest`.
    fn resolved_into(
        &mut self,
        dest: &Place,
        resolved: Resolved,
        operands: Vec<Operand>,
        method: crate::resolve::DefId,
    ) {
        match resolved {
            Resolved::Fn(id) => self
                .b
                .assign(dest.clone(), Rvalue::Call(Callee::Fn(id), operands.into())),
            Resolved::Intrinsic(which, id) => {
                let args = self.db.instances.get(id).args.clone();
                self.intrinsic_into(dest, which, &args, operands)
            }
            Resolved::Builtin => self.builtin_method_into(dest, method, operands),
        }
    }

    /// A trait method the compiler implements, called with `operands`:
    /// an operator on primitives, a comparison, or `Call::call` on a
    /// function or closure with its arguments in a tuple.
    pub(super) fn builtin_method_into(&mut self, dest: &Place, method: crate::resolve::DefId, operands: Vec<Operand>) {
        let trait_def = self.db.def(method).parent.expect("a trait method belongs to its trait");
        let trait_name = self.db.core_name(trait_def).map(str::to_string);
        let first_ty = crate::mir::types::operand_ty(self.db, &self.b.body, &operands[0]).expect("operands are valid");
        match trait_name.as_deref() {
            Some("Eq") | Some("Ord") => {
                let TyKind::Ref { to, .. } = *self.db.types.kind(first_ty) else {
                    unreachable!("`Eq` and `Ord` take references")
                };
                let [a, b]: [Operand; 2] = operands.try_into().expect("`eq` and `cmp` take two operands");
                let value = match trait_name.as_deref() {
                    Some("Eq") => compare::equal(&mut self.b, self.db, to, a, b),
                    _ => compare::order(&mut self.b, self.db, to, a, b),
                };
                self.b.assign(dest.clone(), Rvalue::Use(value));
            }
            Some("Call") => {
                let [function, tuple]: [Operand; 2] = operands.try_into().expect("`call` takes the callee and a tuple");
                let tuple_ty =
                    crate::mir::types::operand_ty(self.db, &self.b.body, &tuple).expect("operands are valid");
                let tuple = self.b.temp_of(tuple_ty, Rvalue::Use(tuple));
                let (fields, _) = crate::mir::types::fields(self.db, tuple_ty).expect("call arguments are a tuple");
                let mut args = Vec::new();
                for (index, field) in fields.into_iter().enumerate() {
                    args.push(self.read(tuple.project(Proj::Field(index as u32)), field));
                }
                let TyKind::Ref { to, .. } = *self.db.types.kind(first_ty) else {
                    unreachable!("`call` takes its callee by reference")
                };
                match self.db.types.kind(to).clone() {
                    TyKind::Closure { .. } => {
                        args.insert(0, function);
                        let body = self.closure_instance(to);
                        self.b.assign(dest.clone(), Rvalue::Call(Callee::Fn(body), args.into()));
                    }
                    _ => {
                        let place = function.place().expect("a reference operand reads a place").clone();
                        let function = Operand::Copy(place.project(Proj::Deref));
                        self.b
                            .assign(dest.clone(), Rvalue::Call(Callee::Value(function), args.into()));
                    }
                }
            }
            Some(_) => {
                let op = self.builtin_op(method);
                self.primitive_into(dest, op, first_ty, operands);
            }
            None => unreachable!("built-in implementations are of core traits"),
        }
    }

    /// The primitive operation of a core operator trait's method.
    fn builtin_op(&mut self, method: crate::resolve::DefId) -> Op {
        let name = self
            .db
            .def(method)
            .name
            .map(|n| self.db.name(n).to_string())
            .unwrap_or_default();
        let op = match name.as_str() {
            "add" => BinOp::Add,
            "sub" => BinOp::Sub,
            "mul" => BinOp::Mul,
            "div" => BinOp::Div,
            "rem" => BinOp::Rem,
            "bit_and" => BinOp::BitAnd,
            "bit_or" => BinOp::BitOr,
            "bit_xor" => BinOp::BitXor,
            "shl" => BinOp::Shl,
            "shr" => BinOp::Shr,
            "neg" => return Op::Unary(crate::mir::stmt::UnOp::Neg),
            "bit_not" => return Op::Unary(crate::mir::stmt::UnOp::BitNot),
            other => unreachable!("`{other}` is not an operator method"),
        };
        super::ops::op_binary(op)
    }

    /// Writes the result of the intrinsic `which` on `operands` to `dest`.
    /// `args` are the call's generic arguments, which `@typeinfo`,
    /// `@typename`, `@sizeof` and `@alignof` describe.
    pub(super) fn intrinsic_into(&mut self, dest: &Place, which: Intrinsic, args: &[Arg], operands: Vec<Operand>) {
        let value = match (intrinsic_ops::op(which), operands.as_slice(), args) {
            (IntrinsicOp::Binary(op), [a, b], _) => Rvalue::Binary(op, a.clone(), b.clone()),
            (IntrinsicOp::Unary(op), [a], _) => Rvalue::Unary(op, a.clone()),
            (IntrinsicOp::TypeInfo, [], [Arg::Ty(ty)]) => {
                let viewer = Viewer::Module(self.db.def(self.owner).module);
                Rvalue::Use(Operand::Const(Const::TypeInfo { ty: *ty, viewer }))
            }
            (IntrinsicOp::TypeName, [], [Arg::Ty(ty)]) => {
                let name = crate::sema::display::show(self.db, *ty);
                Rvalue::Use(Operand::Const(Const::Str(self.db.interner.intern(&name))))
            }
            (IntrinsicOp::SizeOf, [], [Arg::Ty(ty)]) => {
                let size = self.db.layout(*ty).size;
                Rvalue::Use(crate::mir::builder::Builder::int(self.db, size as i64))
            }
            (IntrinsicOp::AlignOf, [], [Arg::Ty(ty)]) => {
                let align = self.db.layout(*ty).align;
                Rvalue::Use(crate::mir::builder::Builder::int(self.db, align as i64))
            }
            (IntrinsicOp::Runtime, _, _) => Rvalue::Intrinsic(which, operands.into()),
            (op, _, _) => unreachable!("{which:?} lowers to {op:?}, which takes other arguments"),
        };
        self.b.assign(dest.clone(), value);
    }

    /// `@name(args)`. Its comptime arguments, such as the `T` of
    /// `@typename(T)`, are generic arguments, already in `how`; the rest
    /// are operands.
    pub(super) fn builtin_into(&mut self, dest: &Place, expr: ExprId, args: &[ExprId]) {
        let how = self.t().calls[&expr].clone();
        let def = match &how {
            ThirCallee::Fn { def, .. } => *def,
            ThirCallee::Intrinsic { which, .. } => resolve::intrinsic_fn(self.db, *which),
            other => unreachable!("a builtin is a function, not {other:?}"),
        };
        let args = crate::sema::items::runtime_args(self.db, def, args, 0);
        let operands = self.arguments(None, &args);
        self.callee_into(dest, &how, operands);
    }

    // ---------------------------------------------------------------------
    // Method calls

    /// `base.name(args)`, or `base?.name(args)` when `optional`.
    fn method_call_into(&mut self, dest: &Place, expr: ExprId, base: ExprId, args: &[ExprId], optional: bool) {
        let how = self.t().calls[&expr].clone();
        let receiver_kind = self.t().receivers[&expr];
        let bool_ty = self.prim(Prim::Bool);
        let base_place = self.place(base);
        let (receiver, absent) = match optional {
            false => (base_place, None),
            true => {
                let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(base_place.clone())));
                let (_, absent) = self.b.branch(present);
                (base_place.project(Proj::Present), Some(absent))
            }
        };
        let receiver_ty = self.place_ty(&receiver);
        let mut passed = match receiver_kind {
            Receiver::AsIs => self.read(receiver.clone(), receiver_ty),
            Receiver::Ref | Receiver::RefMut => {
                let mutable = receiver_kind == Receiver::RefMut;
                let ty = self.db.types.intern(TyKind::Ref { mutable, to: receiver_ty });
                Operand::Copy(self.b.temp_of(ty, Rvalue::Ref { mutable, place: receiver.clone() }))
            }
            Receiver::Deref => {
                let target = receiver.project(Proj::Deref);
                let ty = self.place_ty(&target);
                self.read(target, ty)
            }
        };
        if let Some((coercion, to)) = self.t().coerced.get(&base).copied()
            && coercion != Coercion::Never
        {
            let to = self.mono(to);
            passed = Operand::Copy(self.b.temp_of(to, Rvalue::Coerce(coercion, passed, to)));
        }
        let result = match optional {
            false => dest.clone(),
            true => {
                let optional_ty = self.place_ty(dest);
                let TyKind::Optional(inner) = *self.db.types.kind(optional_ty) else {
                    unreachable!("`?.` gives an optional")
                };
                self.b.temp(inner)
            }
        };
        match how {
            ThirCallee::Dynamic { method } => {
                let object_ty =
                    crate::mir::types::operand_ty(self.db, &self.b.body, &passed).expect("operands are valid");
                let slot = self.vtable_slot(method, object_ty);
                let operands = self.arguments(None, args);
                let callee = Callee::Dynamic { method: slot, object: passed };
                self.b.assign(result.clone(), Rvalue::Call(callee, operands.into()));
            }
            how => {
                // Comptime parameters are generic arguments of the instance;
                // the arguments start after the receiver.
                let args = match &how {
                    ThirCallee::Fn { def, .. } => crate::sema::items::runtime_args(self.db, *def, args, 1),
                    _ => args.to_vec(),
                };
                let operands = self.arguments(Some(passed), &args);
                self.callee_into(&result, &how, operands);
            }
        }
        if let Some(absent) = absent {
            let optional_ty = self.place_ty(dest);
            let inner_ty = self.place_ty(&result);
            let value = self.read(result, inner_ty);
            self.b
                .assign(dest.clone(), Rvalue::Coerce(Coercion::WrapOptional, value, optional_ty));
            let join = self.b.body.add_block();
            self.b.goto(join);
            self.b.switch_to(absent);
            self.b.assign(dest.clone(), Rvalue::Null(optional_ty));
            self.b.goto(join);
        }
    }

    /// The position of `method` in the vtable of a reference to `any(..)`
    /// (see `mono::vtable_methods`).
    fn vtable_slot(&mut self, method: crate::resolve::DefId, object_ty: TyId) -> u32 {
        let TyKind::Ref { to, .. } = *self.db.types.kind(object_ty) else {
            unreachable!("a dynamic call is made through a reference")
        };
        let TyKind::Any(traits) = self.db.types.kind(to).clone() else {
            unreachable!("a dynamic call is made on `any`")
        };
        let methods = crate::mir::mono::vtable_methods(self.db, &traits);
        let slot = methods.iter().position(|&(m, _)| m == method);
        slot.expect("the method belongs to one of the object's traits") as u32
    }

    // ---------------------------------------------------------------------
    // Functions as values

    /// A function or trait method used as a value of `fn` type. A function
    /// the compiler supplies, such as `Vec::len` or `Add::add` on `int`,
    /// gets a body that performs the operation on its arguments (see
    /// `Lowerer::supplied_body`), so it can be a value like any other.
    pub(super) fn function_value(&mut self, callee: &ThirCallee) -> Operand {
        let id = match callee {
            ThirCallee::Fn { def, args } => {
                let args = self.mono_args(args);
                self.db.instances.intern(Instance { item: Item::Def(*def), args })
            }
            ThirCallee::Intrinsic { which, args } => {
                let def = resolve::intrinsic_fn(self.db, *which);
                let args = self.mono_args(args);
                self.db.instances.intern(Instance { item: Item::Def(def), args })
            }
            ThirCallee::Trait { method, self_ty, trait_args, args } => match self.trait_resolved(callee) {
                Resolved::Fn(id) | Resolved::Intrinsic(_, id) => id,
                // The trait's own declaration, instantiated for the type.
                Resolved::Builtin => {
                    let self_ty = self.mono(*self_ty);
                    let (trait_args, own) = (self.mono_args(trait_args), self.mono_args(args));
                    let args = trait_args
                        .iter()
                        .cloned()
                        .chain([Arg::Ty(self_ty)])
                        .chain(own.iter().cloned());
                    self.db
                        .instances
                        .intern(Instance { item: Item::Def(*method), args: args.collect() })
                }
            },
            other => unreachable!("{other:?} is only ever called"),
        };
        Operand::Const(Const::Fn(id))
    }
}
