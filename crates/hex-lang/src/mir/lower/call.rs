//! Calls: of functions, trait methods, intrinsics and `any` methods,
//! calls of values, and functions used as values.
//!
//! The checker recorded what each call calls (`thir::Callee`), with a
//! method's receiver already the first argument. A function becomes an
//! instance with its generic arguments filled in; a trait method is
//! resolved to its impl now that the types are concrete (`resolve`); an
//! intrinsic becomes its MIR operation or an `Rvalue::Intrinsic`
//! (`tables::intrinsic_ops`); a method of an `any` value is called through
//! its vtable; a value of function type is called through
//! `Callee::Value`; and a closure calls its own body with a reference to
//! the closure first.

use super::{Lowerer, ops::Op};
use crate::{
    mir::{
        builder::LeavingTerm,
        builtins::{self, BuiltinOp},
        compare,
        instance::Item,
        operand::{Const, Operand},
        place::{Place, Proj},
        resolve::{self, Resolved},
        stmt::{Callee, Rvalue},
        tables::intrinsic_ops::{self, IntrinsicOp},
        types,
    },
    resolve::DefId,
    sema::{
        tables::intrinsics::Intrinsic,
        thir::{Callee as ThirCallee, TExprId},
        ty::{Arg, List, TyId, TyKind},
    },
};

impl Lowerer<'_> {
    /// A call of `callee` with the argument nodes `args`.
    pub(super) fn call_into(&mut self, dest: &Place, callee: &ThirCallee, args: &[TExprId]) {
        let mut operands = self.arguments(args);
        match *callee {
            ThirCallee::Dynamic { method } if !operands.is_empty() => {
                let object = operands.remove(0);
                // The checker makes a dynamic call only through a reference
                // to an `any(..)`, of a dynamic method of its traits.
                let object_ty = self.operand_ty(&object);
                let found = match self.db.types.kind(object_ty) {
                    TyKind::Ref { to, .. } => crate::mir::vtable::method_route(self.db, to, method),
                    _ => None,
                };
                let Some((route, slot)) = found else {
                    self.malformed("a dynamic call has no slot to call");
                    operands.insert(0, object);
                    return self.abstract_into(dest, operands);
                };
                let callee = Callee::Dynamic { route, slot, object };
                self.b.assign(*dest, Rvalue::Call(callee, operands.into()));
            }
            _ => self.callee_into(dest, callee, operands),
        }
    }

    /// The operands of a call, in order.
    fn arguments(&mut self, args: &[TExprId]) -> Vec<Operand> {
        args.iter().map(|&arg| self.operand(arg)).collect()
    }

    /// Calls the value `callee`, of function or closure type, which the
    /// checker calls as a value only when its type is one of the two.
    pub(super) fn value_call_into(&mut self, dest: &Place, callee: TExprId, args: &[TExprId]) {
        let ty = self.ty(callee);
        match self.db.types.kind(ty) {
            TyKind::Closure { id, args: closure_args, .. } => {
                let place = self.place(callee);
                let env = compare::borrow(&mut self.b, self.db, place, ty);
                let mut operands = vec![env];
                operands.extend(self.arguments(args));
                match self.instance(Item::Closure(id), closure_args) {
                    Some(body) => self.b.assign(*dest, Rvalue::Call(Callee::Fn(body), operands.into())),
                    None => self.abstract_into(dest, operands),
                }
            }
            // Calling borrows the callee, as `Call::call(f: &Self, ..)` does,
            // so even a callee whose type is a move-only `F` is
            // only read; a function value itself is always copyable.
            TyKind::Fn { .. } => {
                let function = match self.is_place(callee) {
                    true => Operand::Copy(self.place(callee)),
                    false => self.operand(callee),
                };
                let operands = self.arguments(args);
                self.b
                    .assign(*dest, Rvalue::Call(Callee::Value(function), operands.into()));
            }
            _ => {
                self.malformed("a value of neither function nor closure type is called");
                let operands = self.arguments(args);
                self.abstract_into(dest, operands);
            }
        }
    }

    /// Writes the result of calling `how` with `operands` to `dest`. Only
    /// an instance knows which body a call runs.
    fn callee_into(&mut self, dest: &Place, how: &ThirCallee, operands: Vec<Operand>) {
        let (resolved, def) = match how {
            ThirCallee::Fn { def, args } => {
                let args = self.mono_args(*args);
                (resolve::function(self.db, *def, args), *def)
            }
            ThirCallee::Trait { method, self_ty, trait_args, args } => {
                let self_ty = self.mono(*self_ty);
                let (trait_args, args) = (self.mono_args(*trait_args), self.mono_args(*args));
                (
                    resolve::trait_method(self.db, *method, self_ty, trait_args, args),
                    *method,
                )
            }
            ThirCallee::Intrinsic { which, args, .. } => {
                let args = self.mono_args(*args);
                return self.intrinsic_into(dest, *which, args, operands);
            }
            // A dynamic call without an object is never made: the object
            // is the method's receiver.
            ThirCallee::Primitive | ThirCallee::Dynamic { .. } => {
                self.malformed("a primitive or dynamic call reached the general call");
                return self.abstract_into(dest, operands);
            }
        };
        match self.known(resolved) {
            Some(resolved) => self.resolved_into(dest, resolved, operands, def),
            None => self.abstract_into(dest, operands),
        }
    }

    /// Writes the result of a resolved call of `method` to `dest`.
    fn resolved_into(&mut self, dest: &Place, resolved: Resolved, operands: Vec<Operand>, method: DefId) {
        match resolved {
            Resolved::Fn(id) => self.b.assign(*dest, Rvalue::Call(Callee::Fn(id), operands.into())),
            Resolved::Intrinsic(which, id) => {
                let args = self.db.instances.get(id).args;
                self.intrinsic_into(dest, which, args, operands)
            }
            Resolved::Builtin => self.builtin_method_into(dest, method, operands),
        }
    }

    /// A trait method the compiler implements, called with `operands`: an
    /// operator on primitives, a comparison, `Empty::empty` on an anonymous
    /// struct, `From::from` into the argument's own type, or `Call::call` on
    /// a function or closure with its arguments in a tuple
    /// (`mir::builtins`, whose table is checked against `core` when the
    /// database is made). The operands are those the method declares: two
    /// references for `eq` and `cmp`, none for `empty`, the value for
    /// `from`, the callee's reference and a tuple for `call`, and one or two
    /// primitives for an operator.
    pub(super) fn builtin_method_into(&mut self, dest: &Place, method: DefId, operands: Vec<Operand>) {
        let Some(op) = builtins::op(self.db, method) else {
            self.malformed("a built-in implementation is of a method the compiler does not write");
            return self.abstract_into(dest, operands);
        };
        match (op, operands.as_slice()) {
            (BuiltinOp::Equal | BuiltinOp::Order, [a, b]) => {
                let (a, b) = (a.clone(), b.clone());
                let a_ty = self.operand_ty(&a);
                let TyKind::Ref { to, .. } = self.db.types.kind(a_ty) else {
                    self.malformed("`eq` or `cmp` is given something other than a reference");
                    return self.abstract_into(dest, vec![a, b]);
                };
                let value = match op {
                    BuiltinOp::Equal => compare::equal(&mut self.b, self.db, to, a.clone(), b.clone()),
                    _ => compare::order(&mut self.b, self.db, to, a.clone(), b.clone()),
                };
                match self.known(value) {
                    Some(value) => self.b.assign(*dest, Rvalue::Use(value)),
                    None => self.abstract_into(dest, vec![a, b]),
                }
            }
            (BuiltinOp::Identity, [value]) => {
                let value = value.clone();
                self.b.assign(*dest, Rvalue::Use(value));
            }
            (BuiltinOp::Empty, []) => {
                let ty = self.place_ty(dest);
                match self.builtin_empty(ty) {
                    Some(value) => self.b.assign(*dest, value),
                    None => self.abstract_into(dest, Vec::new()),
                }
            }
            (BuiltinOp::Call, [function, tuple]) => {
                let (function, tuple) = (function.clone(), tuple.clone());
                self.builtin_call_into(dest, function, tuple);
            }
            (BuiltinOp::Binary(op), [_, _]) => {
                let ty = self.operand_ty(&operands[0]);
                self.primitive_into(dest, Some(Op::Binary(op)), ty, operands);
            }
            (BuiltinOp::Unary(op), [_]) => {
                let ty = self.operand_ty(&operands[0]);
                self.primitive_into(dest, Some(Op::Unary(op)), ty, operands);
            }
            _ => {
                self.malformed("a built-in method is given other operands than it declares");
                self.abstract_into(dest, operands);
            }
        }
    }

    /// `Empty::empty()` for the anonymous struct `ty`, implemented by the
    /// compiler: the struct of each field's own `Empty::empty()`, in field
    /// order. A field that is itself an anonymous struct is built the same
    /// way, so the walk ends with the type's nesting. `None` once the
    /// failure is reported.
    fn builtin_empty(&mut self, ty: TyId) -> Option<Rvalue> {
        crate::stack::deep(|| {
            // The compiler implements `Empty` only for anonymous structs
            // (`sema::tables::auto`).
            let TyKind::Record { union: false, fields } = self.db.types.kind(ty) else {
                self.malformed("`empty` is implemented by the compiler for a type other than an anonymous struct");
                return None;
            };
            let field_tys: Vec<TyId> = self.db.types.list(fields).iter().map(|&(_, field)| field).collect();
            let method = self.db.lang.empty.method;
            let mut values = Vec::with_capacity(field_tys.len());
            for field in field_tys {
                let resolved = resolve::trait_method(self.db, method, field, List::EMPTY, List::EMPTY);
                let value = match self.known(resolved)? {
                    Resolved::Fn(id) => Rvalue::Call(Callee::Fn(id), Box::new([])),
                    Resolved::Intrinsic(which, _) => Rvalue::Intrinsic(which, Box::new([])),
                    Resolved::Builtin => self.builtin_empty(field)?,
                };
                let temp = self.b.temp_of(field, value);
                values.push(self.read(temp, field));
            }
            Some(Rvalue::Aggregate(ty, values.into()))
        })
    }

    /// `Call::call(function, tuple)` on a function or closure, implemented
    /// by the compiler: the callee called with the tuple's fields.
    fn builtin_call_into(&mut self, dest: &Place, function: Operand, tuple: Operand) {
        let tuple_ty = self.operand_ty(&tuple);
        let tuple = self.b.temp_of(tuple_ty, Rvalue::Use(tuple));
        let function_ty = self.operand_ty(&function);
        // `Call` takes its callee by reference and its arguments as a
        // tuple, and the compiler implements it only for functions and
        // closures.
        let (Some((fields, false)), TyKind::Ref { to, .. }) =
            (types::fields(self.db, tuple_ty), self.db.types.kind(function_ty))
        else {
            self.malformed("`call` is given other than a callee's reference and a tuple");
            return self.abstract_into(dest, vec![function, Operand::Copy(tuple)]);
        };
        let mut args = Vec::with_capacity(fields.len() + 1);
        for (index, field) in fields.into_iter().enumerate() {
            let place = self.project(tuple, Proj::Field(index as u32));
            args.push(self.read(place, field));
        }
        match self.db.types.kind(to) {
            TyKind::Closure { id, args: closure_args, .. } => {
                args.insert(0, function);
                match self.instance(Item::Closure(id), closure_args) {
                    Some(body) => self.b.assign(*dest, Rvalue::Call(Callee::Fn(body), args.into())),
                    None => self.abstract_into(dest, args),
                }
            }
            TyKind::Fn { .. } => {
                // The reference is held in a place of its own, whatever
                // the operand was, so the function can be read through it.
                let reference = self.b.temp_of(function_ty, Rvalue::Use(function));
                let function = Operand::Copy(self.project(reference, Proj::Deref));
                self.b.assign(*dest, Rvalue::Call(Callee::Value(function), args.into()));
            }
            _ => {
                self.malformed("`call` is built in for neither a function nor a closure");
                args.insert(0, function);
                self.abstract_into(dest, args);
            }
        }
    }

    /// Writes the result of the intrinsic `which` on `operands` to `dest`.
    /// `args` are the call's generic arguments, which `@typeinfo`,
    /// `@layout`, `@typeid`, `@typename`, `@sizeof` and `@alignof`
    /// describe. `core` declares each
    /// intrinsic with the operands and generic arguments its operation
    /// takes; a call that gives others keeps the body from running.
    pub(super) fn intrinsic_into(&mut self, dest: &Place, which: Intrinsic, args: List<Arg>, operands: Vec<Operand>) {
        // The one type argument of the intrinsics that describe a type.
        let ty_arg = match self.db.types.list(args) {
            &[Arg::Ty(ty)] => Some(ty),
            _ => None,
        };
        let value = match (intrinsic_ops::op(which), operands.as_slice(), ty_arg) {
            (IntrinsicOp::Binary(op), [a, b], _) => Rvalue::Binary(op, a.clone(), b.clone()),
            (IntrinsicOp::Unary(op), [a], _) => Rvalue::Unary(op, a.clone()),
            // What describes a type is known only for a concrete type.
            (
                IntrinsicOp::TypeInfo
                | IntrinsicOp::Layout
                | IntrinsicOp::TypeId
                | IntrinsicOp::TypeName
                | IntrinsicOp::SizeOf
                | IntrinsicOp::AlignOf,
                [],
                Some(ty),
            ) if !self.concrete(ty) => Rvalue::Abstract(Box::new([])),
            (IntrinsicOp::TypeInfo, [], Some(ty)) => {
                let module = self.db.def(self.owner).module;
                Rvalue::Use(Operand::Const(Const::TypeInfo { ty, module }))
            }
            (IntrinsicOp::Layout, [], Some(ty)) => Rvalue::Use(Operand::Const(Const::Layout(ty))),
            (IntrinsicOp::TypeId, [], Some(ty)) => Rvalue::Use(Operand::Const(Const::TypeId(ty))),
            (IntrinsicOp::TypeName, [], Some(ty)) => {
                let name = crate::sema::display::show(self.db, ty);
                Rvalue::Use(Operand::Const(Const::Str(self.db.interner.intern(&name))))
            }
            (IntrinsicOp::SizeOf, [], Some(ty)) => {
                // A size past the limit is refused before a body is lowered
                // (`mir::sized`), and the limit is below `i64::MAX`.
                let size = self.db.layout(ty).size;
                match i64::try_from(size) {
                    Ok(size) => Rvalue::Use(crate::mir::builder::Builder::int(self.db, size)),
                    Err(_) => {
                        self.malformed("a size past the limit is lowered");
                        return self.abstract_into(dest, Vec::new());
                    }
                }
            }
            (IntrinsicOp::AlignOf, [], Some(ty)) => {
                let align = self.db.layout(ty).align;
                Rvalue::Use(crate::mir::builder::Builder::int(self.db, align as i64))
            }
            (IntrinsicOp::Len, [reference], _) => {
                let reference = self.held(reference.clone());
                Rvalue::Len(self.project(reference, crate::mir::Proj::Deref))
            }
            (IntrinsicOp::Element { mutable }, [slice, index], _) => {
                let slice = self.held(slice.clone());
                let items = self.project(slice, crate::mir::Proj::Deref);
                let at = self.b.index_local(self.db, index.clone());
                let place = self.project(items, crate::mir::Proj::Index(at));
                Rvalue::Ref { mutable, place }
            }
            (IntrinsicOp::Trap(trap), [], _) => {
                self.b.end(LeavingTerm::Trap(trap));
                return;
            }
            (IntrinsicOp::Runtime, _, _) => Rvalue::Intrinsic(which, operands.into()),
            _ => {
                self.malformed("an intrinsic is given other operands than its operation takes");
                return self.abstract_into(dest, operands);
            }
        };
        self.b.assign(*dest, value);
    }

    /// A place holding `operand`: the place it reads, or a new temporary
    /// holding a constant.
    fn held(&mut self, operand: Operand) -> Place {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => place,
            Operand::Const(_) => {
                let ty = self.operand_ty(&operand);
                self.b.temp_of(ty, Rvalue::Use(operand))
            }
        }
    }

    // ---------------------------------------------------------------------
    // Functions as values

    /// A function or trait method used as a value of `fn` type, which only
    /// an instance knows. A function the compiler supplies, such as
    /// `List::len` or `Add::add` on `int`, gets a body that performs the
    /// operation on its arguments (see `Lowerer::supplied_body`), so it
    /// can be a value like any other.
    pub(super) fn function_value(&mut self, callee: &ThirCallee) -> Option<Operand> {
        let id = match callee {
            ThirCallee::Fn { def, args } => {
                let args = self.mono_args(*args);
                self.instance(Item::Def(*def), args)
            }
            ThirCallee::Intrinsic { def: Some(def), args, .. } => {
                let args = self.mono_args(*args);
                self.instance(Item::Def(*def), args)
            }
            ThirCallee::Trait { method, self_ty, trait_args, args } => {
                let self_ty = self.mono(*self_ty);
                let (trait_args, own) = (self.mono_args(*trait_args), self.mono_args(*args));
                let resolved = resolve::trait_method(self.db, *method, self_ty, trait_args, own);
                match self.known(resolved)? {
                    Resolved::Fn(id) | Resolved::Intrinsic(_, id) => Some(id),
                    // The trait's own declaration, instantiated for the type.
                    Resolved::Builtin => {
                        let args = self.db.types.join(trait_args, Some(Arg::Ty(self_ty)), own);
                        self.instance(Item::Def(*method), args)
                    }
                }
            }
            // An intrinsic the checker calls itself is only ever called,
            // and a primitive or dynamic callee is never a value.
            ThirCallee::Intrinsic { def: None, .. } | ThirCallee::Primitive | ThirCallee::Dynamic { .. } => {
                self.malformed("a callee that is never a value is used as one");
                None
            }
        }?;
        Some(Operand::Const(Const::Fn(id)))
    }
}
