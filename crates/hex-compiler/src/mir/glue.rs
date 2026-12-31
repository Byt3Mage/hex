//! Functions that no program writes, made as MIR, so that the interpreter and
//! every back end run the same one: what drops each type, what compares and
//! clones the types that no impl can name (spec 6.5.12), and what calls one kind
//! of value as another.
//!
//! `method` lists the traits that the compiler implements, and what each method
//! runs.
//!
//! # How to add a trait
//!
//! Add its row to `types::table`, and what its method does to `Writer::method`.

use hex_syntax::{index::Idx, list::List, span::Span};

use super::{
    BinOp, BlockId, Body, Callee, Compare, ConstKind, Convert, Exit, LocalId, Mode, Operand, Owner, Part, PlaceId,
    Step, Stmt, UnOp, Value,
    build::Builder,
    instance::{Code, Glue, Target, call_method, closure_kind, known, signature_of},
};
use crate::{
    bodies::tree::FnRef,
    db::Db,
    resolve::{DefId, DefKind},
    types::{
        closures::CallKind,
        traits,
        ty::{Arg, Field, TyId, TyKind},
        values::TAG_BITS,
    },
};

/// What the method `of` of a trait that the compiler implements for its type
/// runs.
pub(super) fn method(db: &mut Db, of: FnRef) -> Target {
    let ty = first(db, of);
    let is_int = matches!(db.types.kind(ty), TyKind::Int { .. } | TyKind::Size { .. });
    let parent = db.def(of.def).parent;
    let name = parent.and_then(|parent| db.core_name(parent)).unwrap_or_default();
    // What `core` writes for all integers at once.
    let counted = format!("int_{}", db.name_of(of.def));
    let path = match name {
        "Eq" => return Target::Code(Code::Glue(Glue::Compare { how: Compare::Eq, ty })),
        "Format" if is_int => ["format", "int"],
        "Debug" if is_int => ["format", "debug_int"],
        "Step" if is_int => ["iter", counted.as_str()],
        _ => return Target::Code(Code::Glue(Glue::Method(of))),
    };
    match db.core_path(&path) {
        Some(def) => {
            let args = db.types.list_of(&[Arg::Ty(ty)]);
            Target::Code(Code::Fn(FnRef { def, args }))
        }
        None => Target::Unknown(of.def),
    }
}

/// The type that a trait's method is of.
fn first(db: &Db, of: FnRef) -> TyId {
    match db.types.list(of.args).first() {
        Some(&Arg::Ty(ty)) => ty,
        _ => unreachable!("a trait's method starts with the type that implements it"),
    }
}

pub(super) fn write(db: &mut Db, glue: Glue) -> Body {
    match glue {
        Glue::Drop(ty) => {
            let pointer = raw(db, ty);
            let void = db.types.intern(TyKind::Void);
            Writer::new(db, glue, &[pointer], void).drop_parts(ty)
        }
        Glue::Compare { how, ty } => {
            let own = reference(db, false, ty);
            let ret = db.types.intern(TyKind::Bool);
            Writer::new(db, glue, &[own, own], ret).compare(how, ty)
        }
        Glue::Method(of) => {
            let signature = db.signature(of.def);
            let subst = db.member_subst(of.def, of.args);
            let mut tys = Vec::with_capacity(signature.params.len() + 1);
            for ty in signature.params.iter().copied().chain([signature.ret]) {
                let ty = subst.ty(db, None, ty);
                tys.push(known(db, ty));
            }
            let ret = tys.pop().expect("the result is the last");
            Writer::new(db, glue, &tys, ret).method(of)
        }
        Glue::Call { ty, kind, params } => {
            let own = match kind {
                CallKind::Call => reference(db, false, ty),
                CallKind::CallMut => reference(db, true, ty),
                CallKind::CallOnce => ty,
            };
            let mut tys = vec![own];
            tys.extend_from_slice(db.types.list(params));
            let ret = called(db, ty, kind, params);
            Writer::new(db, glue, &tys, ret).call_value(ty, kind, params)
        }
        Glue::Function(ty) => {
            let (params, ret) = signature_of(db, ty).expect("a closure has a signature");
            Writer::new(db, glue, &params, ret).function(ty)
        }
        Glue::Tag(ty) | Glue::TagName(ty) => {
            let own = reference(db, false, ty);
            let parts = named_parts(db, ty);
            let ret = match glue {
                Glue::Tag(_) => {
                    let void = db.types.intern(TyKind::Void);
                    let parts: Vec<(Field, TyId)> = parts.iter().map(|&(name, _)| (name, void)).collect();
                    let fields = db.types.list_of(&parts);
                    db.types.intern(TyKind::Record { union: true, fields })
                }
                _ => {
                    let text = db.types.intern(TyKind::Str);
                    reference(db, false, text)
                }
            };
            Writer::new(db, glue, &[own], ret).tag(ty, &parts, ret)
        }
        Glue::Destruct(ty) => {
            let parts = named_parts(db, ty);
            let fields = db.types.list_of(&parts);
            let union = is_union(db, ty);
            let ret = db.types.intern(TyKind::Record { union, fields });
            Writer::new(db, glue, &[ty], ret).destruct(ty)
        }
    }
}

/// The type of what a call of a value of the type `ty` gives.
fn called(db: &mut Db, ty: TyId, kind: CallKind, params: List<TyId>) -> TyId {
    if let Some((_, ret)) = signature_of(db, ty) {
        return ret;
    }
    let method = call_method(db, ty, kind, params).expect("`core` has the call traits");
    let ret = db.signature(method.def).ret;
    let ret = db.member_subst(method.def, method.args).ty(db, None, ret);
    known(db, ret)
}

fn reference(db: &mut Db, mutable: bool, to: TyId) -> TyId {
    let origin = db.types.erased;
    db.types.intern(TyKind::Ref { mutable, origin, to })
}

fn raw(db: &mut Db, to: TyId) -> TyId {
    db.types.intern(TyKind::Raw { mutable: true, to })
}

/// Whether `ty` is a tagged union, declared or anonymous.
pub fn is_union(db: &mut Db, ty: TyId) -> bool {
    match db.types.kind(ty) {
        TyKind::Named { def, .. } => (db.def(def).kind == DefKind::Union) && !db.fields(def).raw,
        TyKind::Record { union, .. } => union,
        _ => false,
    }
}

/// The names and the types of the parts of a struct or union.
fn named_parts(db: &mut Db, ty: TyId) -> Vec<(Field, TyId)> {
    let names: Vec<Field> = match db.types.kind(ty) {
        TyKind::Named { def, .. } => db.fields(def).fields.iter().map(|field| field.name).collect(),
        TyKind::Record { fields, .. } => db.types.list(fields).iter().map(|&(name, _)| name).collect(),
        _ => Vec::new(),
    };
    names.into_iter().zip(db.held(ty).iter().copied()).collect()
}

/// The type of the tag of the union `ty`, and its value for each variant.
pub fn tags(db: &mut Db, ty: TyId) -> (TyId, Vec<i128>) {
    let (backing, tags) = match db.types.kind(ty) {
        TyKind::Named { def, .. } => {
            let fields = db.fields(def);
            (fields.backing, fields.tags.clone())
        }
        TyKind::Record { fields, .. } => (None, (0..fields.len() as i128).collect()),
        _ => (None, Vec::new()),
    };
    let own = TyKind::Int { signed: false, bits: TAG_BITS as u8 };
    (backing.unwrap_or_else(|| db.types.intern(own)), tags)
}

/// Writes one body. Nothing in it is from the source, so nothing has a span.
struct Writer<'a> {
    db: &'a mut Db,
    b: Builder,
}

impl<'a> Writer<'a> {
    fn new(db: &'a mut Db, glue: Glue, params: &[TyId], ret: TyId) -> Writer<'a> {
        let mut b = Builder::new(Owner::Glue(glue), params.len());
        for &ty in [ret].iter().chain(params) {
            b.temp(ty, Span::default());
        }
        Writer { db, b }
    }

    fn result(&mut self) -> PlaceId {
        self.b.local_place(LocalId::RESULT)
    }

    fn param(&mut self, index: usize) -> PlaceId {
        self.b.local_place(LocalId::from_index(index + 1))
    }

    fn temp(&mut self, ty: TyId) -> PlaceId {
        let local = self.b.temp(ty, Span::default());
        self.b.local_place(local)
    }

    fn part(&mut self, parent: PlaceId, step: Step, ty: TyId) -> PlaceId {
        let ty = self.b.ty(ty);
        self.b.place(Some(parent), step, ty)
    }

    fn ty(&self, place: PlaceId) -> TyId {
        self.b.body().tables[self.b.body()[place].ty]
    }

    fn intern(&mut self, kind: TyKind) -> TyId {
        self.db.types.intern(kind)
    }

    fn usize(&mut self) -> TyId {
        self.intern(TyKind::Size { signed: false })
    }

    fn constant(&mut self, kind: ConstKind, ty: TyId) -> Operand {
        Operand::Const(self.b.constant(kind, ty))
    }

    fn void(&mut self) -> Operand {
        let ty = self.intern(TyKind::Void);
        self.constant(ConstKind::Void, ty)
    }

    fn stmt(&mut self, stmt: Stmt) {
        self.b.stmt(stmt, Span::default());
    }

    fn set(&mut self, to: PlaceId, value: Value) {
        self.stmt(Stmt::Set { to, value });
    }

    fn hold(&mut self, value: Value, ty: TyId) -> PlaceId {
        let place = self.temp(ty);
        self.set(place, value);
        place
    }

    /// `&place` or `&mut place`.
    fn borrow(&mut self, mutable: bool, place: PlaceId) -> Operand {
        let to = self.ty(place);
        let ty = reference(self.db, mutable, to);
        let value = Value::Borrow { mutable, place, only: List::EMPTY };
        self.read(value, ty)
    }

    /// The value in a place of its own, which is read once.
    fn read(&mut self, value: Value, ty: TyId) -> Operand {
        Operand::Move(self.hold(value, ty))
    }

    fn call(&mut self, to: PlaceId, callee: Callee, args: &[Operand]) {
        let args = self.b.lists().operands.alloc(args);
        let callee = self.b.callee(callee);
        self.stmt(Stmt::Call { to, callee, args });
    }

    fn drop(&mut self, parts: &[Part]) {
        if !parts.is_empty() {
            let parts = self.b.lists().parts.alloc(parts);
            self.stmt(Stmt::Drop(parts));
        }
    }

    fn exit(&mut self, exit: Exit) {
        self.b.exit(exit, Span::default());
    }

    /// Goes to the block beside the value of `on`, or to `otherwise`.
    fn switch(&mut self, on: Operand, cases: &[(i128, BlockId)], otherwise: BlockId) {
        let cases = self.b.lists().cases.alloc(cases);
        self.exit(Exit::Switch { on, cases, otherwise });
    }

    /// Goes on in a new block where `on` is true, and to `no` where it is not.
    fn need(&mut self, on: Operand, no: BlockId) {
        let yes = self.b.block();
        self.switch(on, &[(1, yes)], no);
        self.b.begin(yes);
    }

    /// Runs `each` for every variant of the union in `place`, with its index,
    /// where that is the one it holds. Each way ends its block.
    fn variants(&mut self, place: PlaceId, mut each: impl FnMut(&mut Self, u32)) {
        let ty = self.ty(place);
        let (tag_ty, tags) = tags(self.db, ty);
        if tags.is_empty() {
            return self.exit(Exit::Unreachable);
        }
        let on = Operand::Copy(self.hold(Value::Tag(place), tag_ty));
        let cases: Vec<(i128, BlockId)> = tags.into_iter().map(|tag| (tag, self.b.block())).collect();
        let none = self.b.block();
        self.switch(on, &cases, none);
        for (index, &(_, block)) in cases.iter().enumerate() {
            self.b.begin(block);
            each(self, index as u32);
        }
        self.b.begin(none);
        let is_open = matches!(self.db.types.kind(ty), TyKind::Named { def, .. } if self.db.fields(def).open);
        // It may hold no variant, and then nothing is to drop.
        self.exit(if is_open { Exit::Return } else { Exit::Unreachable });
    }

    /// Runs `each` with every index below `len`, and goes on after the last.
    fn count(&mut self, len: Operand, each: impl FnOnce(&mut Self, LocalId)) {
        let usize_ty = self.usize();
        let bool_ty = self.intern(TyKind::Bool);
        let index = self.b.temp(usize_ty, Span::default());
        let place = self.b.local_place(index);
        let (zero, one) = (
            self.constant(ConstKind::Int(0), usize_ty),
            self.constant(ConstKind::Int(1), usize_ty),
        );
        self.set(place, Value::Use(zero));
        let (head, done) = (self.b.block(), self.b.block());
        self.exit(Exit::Goto(head));
        self.b.begin(head);
        let test = Value::Binary(BinOp::Compare(Compare::Lt), Operand::Copy(place), len);
        let test = self.read(test, bool_ty);
        self.need(test, done);
        each(self, index);
        self.set(
            place,
            Value::Binary(BinOp::Add(Mode::Unchecked), Operand::Copy(place), one),
        );
        self.exit(Exit::Goto(head));
        self.b.begin(done);
    }

    /// How many elements the array or the slice in `place` has.
    fn len(&mut self, place: PlaceId) -> Operand {
        let usize_ty = self.usize();
        Operand::Copy(self.hold(Value::Len(place), usize_ty))
    }

    /// The method `name` of the trait `of`, for `ty`.
    fn trait_method(&mut self, of: &str, ty: TyId) -> Option<FnRef> {
        let def = self.db.core_def(of)?;
        let method = self.required_method(def)?;
        Some(FnRef {
            def: method,
            args: self.db.types.list_of(&[Arg::Ty(ty)]),
        })
    }

    /// The first method of a trait that an impl must give.
    fn required_method(&mut self, def: DefId) -> Option<DefId> {
        let members = self.db.members(def);
        members
            .into_iter()
            .find(|&member| (self.db.def(member).kind == DefKind::Fn) && !self.db.has_default(member))
    }

    fn finish(self) -> Body {
        self.b.finish()
    }

    fn finish_return(mut self) -> Body {
        self.exit(Exit::Return);
        self.finish()
    }

    // ---------------------------------------------------------------------
    // Drops

    /// Drops the value behind the parameter: first by its own `drop`, then each
    /// part (spec 10.4.9).
    fn drop_parts(mut self, ty: TyId) -> Body {
        let pointer = self.param(0);
        let whole = self.part(pointer, Step::Deref, ty);
        let result = self.result();
        let void = self.void();
        self.set(result, Value::Use(void));
        if let TyKind::Own(to) = self.db.types.kind(ty) {
            let inner = self.part(whole, Step::Deref, to);
            let has_drop = self.db.drops(to);
            let parts = [Part::Value(inner), Part::Block(whole)];
            self.drop(&parts[usize::from(!has_drop)..]);
            return self.finish_return();
        }
        if let TyKind::Named { def, .. } = self.db.types.kind(ty)
            && let Some(drop) = self.db.core_def("Drop")
            && traits::impl_for(self.db, drop, def).is_some()
            && let Some(method) = self.trait_method("Drop", ty)
        {
            let own = self.borrow(true, whole);
            self.call(result, Callee::Fn(method), &[own]);
        }
        let is_raw = matches!(self.db.types.kind(ty), TyKind::Named { def, .. } if self.db.fields(def).raw);
        if is_raw {
            return self.finish_return();
        }
        if let TyKind::Array(elem, _) | TyKind::Slice(elem) = self.db.types.kind(ty) {
            let len = self.len(whole);
            self.count(len, |this, index| {
                let elem = this.part(whole, Step::Index(index), elem);
                this.drop(&[Part::Value(elem)]);
            });
            return self.finish_return();
        }
        let held = self.db.held(ty);
        if is_union(self.db, ty) {
            self.variants(whole, |this, index| {
                let own = held[index as usize];
                if this.db.drops(own) {
                    let payload = this.part(whole, Step::Payload(index), own);
                    this.drop(&[Part::Value(payload)]);
                }
                this.exit(Exit::Return);
            });
            return self.finish();
        }
        let mut parts = Vec::with_capacity(held.len());
        for (index, &own) in held.iter().enumerate() {
            if self.db.drops(own) {
                parts.push(Part::Value(self.part(whole, Step::Field(index as u32), own)));
            }
        }
        self.drop(&parts);
        self.finish_return()
    }

    // ---------------------------------------------------------------------
    // Comparisons

    /// Compares what the two parameters refer to. The first two parts that
    /// differ decide (spec 6.5.3).
    fn compare(mut self, how: Compare, ty: TyId) -> Body {
        let (a, b) = (self.param(0), self.param(1));
        let (a, b) = (self.part(a, Step::Deref, ty), self.part(b, Step::Deref, ty));
        let result = self.result();
        let is_equality = matches!(how, Compare::Eq | Compare::Ne);
        match self.db.types.kind(ty) {
            TyKind::Str if !is_equality => {
                let found = self.test_order(how, a, b);
                self.set(result, Value::Use(found));
                return self.finish_return();
            }
            TyKind::Str => {
                let byte = self.intern(TyKind::Int { signed: false, bits: 8 });
                let bytes = self.intern(TyKind::Slice(byte));
                let bytes_ref = reference(self.db, false, bytes);
                let args = [0, 1].map(|index| {
                    let own = self.param(index);
                    self.read(Value::Convert(Convert::Pointer, Operand::Copy(own)), bytes_ref)
                });
                self.call(result, Callee::Compare { how, ty: bytes }, &args);
                return self.finish_return();
            }
            TyKind::Slice(elem) if is_equality && self.is_its_bytes(elem) => {
                let def = self.db.core_path(&["cmp", "same_bytes"]).expect("`core` has it");
                let args = self.db.types.list_of(&[Arg::Ty(elem)]);
                let bool_ty = self.intern(TyKind::Bool);
                let same = self.temp(bool_ty);
                let given = [0, 1].map(|index| Operand::Copy(self.param(index)));
                self.call(same, Callee::Fn(FnRef { def, args }), &given);
                let answer = match how {
                    Compare::Ne => Value::Unary(UnOp::Not, Operand::Copy(same)),
                    _ => Value::Use(Operand::Copy(same)),
                };
                self.set(result, answer);
                return self.finish_return();
            }
            TyKind::Slice(elem) => {
                let usize_ty = self.usize();
                let bool_ty = self.intern(TyKind::Bool);
                let (a_len, b_len) = (self.len(a), self.len(b));
                let differ = self.b.block();
                if is_equality {
                    let same = Value::Binary(BinOp::Compare(Compare::Eq), a_len, b_len);
                    let same = self.read(same, bool_ty);
                    self.need(same, differ);
                }
                // The shorter one ends first.
                let less = Value::Binary(BinOp::Compare(Compare::Lt), a_len, b_len);
                let less = self.read(less, bool_ty);
                let shorter = self.temp(usize_ty);
                let (yes, no, done) = (self.b.block(), self.b.block(), self.b.block());
                self.switch(less, &[(1, yes)], no);
                for (block, len) in [(yes, a_len), (no, b_len)] {
                    self.b.begin(block);
                    self.set(shorter, Value::Use(len));
                    self.exit(Exit::Goto(done));
                }
                self.b.begin(done);
                self.count(Operand::Copy(shorter), |this, index| {
                    let part = |this: &mut Self, of| this.part(of, Step::Index(index), elem);
                    let (a, b) = (part(this, a), part(this, b));
                    this.compare_part(how, a, b);
                });
                self.set(result, Value::Binary(BinOp::Compare(how), a_len, b_len));
                self.exit(Exit::Return);
                self.b.begin(differ);
                self.answer(how == Compare::Ne);
                return self.finish();
            }
            TyKind::Array(elem, _) => {
                let len = self.len(a);
                self.count(len, |this, index| {
                    let part = |this: &mut Self, of| this.part(of, Step::Index(index), elem);
                    let (a, b) = (part(this, a), part(this, b));
                    this.compare_part(how, a, b);
                });
            }
            TyKind::Record { union: true, .. } => {
                let held = self.db.held(ty);
                self.same_variant(a, b, |this, _, lhs, rhs| {
                    this.set(result, Value::Binary(BinOp::Compare(how), lhs, rhs));
                    this.exit(Exit::Return);
                });
                self.variants(a, |this, index| {
                    let own = held[index as usize];
                    let part = |this: &mut Self, of| this.part(of, Step::Payload(index), own);
                    let (a, b) = (part(this, a), part(this, b));
                    this.compare_part(how, a, b);
                    this.answer(holds_when_equal(how));
                });
                return self.finish();
            }
            TyKind::Record { union: false, .. } => {
                let held = self.db.held(ty);
                for (index, &own) in held.iter().enumerate() {
                    let part = |this: &mut Self, of| this.part(of, Step::Field(index as u32), own);
                    let (a, b) = (part(&mut self, a), part(&mut self, b));
                    self.compare_part(how, a, b);
                }
            }
            _ => {
                let found = self.test(how, a, b);
                self.set(result, Value::Use(found));
                return self.finish_return();
            }
        }
        self.answer(holds_when_equal(how));
        self.finish()
    }

    /// Goes on where the two unions, of one type, hold the same variant. Where
    /// they do not, `differ` ends the way, with the two tags.
    fn same_variant(&mut self, a: PlaceId, b: PlaceId, differ: impl FnOnce(&mut Self, TyId, Operand, Operand)) {
        let ty = self.ty(a);
        let bool_ty = self.intern(TyKind::Bool);
        let (tag_ty, _) = tags(self.db, ty);
        let [lhs, rhs] = [a, b].map(|place| Operand::Copy(self.hold(Value::Tag(place), tag_ty)));
        let same = self.read(Value::Binary(BinOp::Compare(Compare::Eq), lhs, rhs), bool_ty);
        let (yes, no) = (self.b.block(), self.b.block());
        self.switch(same, &[(1, yes)], no);
        self.b.begin(no);
        differ(self, tag_ty, lhs, rhs);
        self.b.begin(yes);
    }

    /// Gives `answer` back.
    fn answer(&mut self, answer: bool) {
        let result = self.result();
        let bool_ty = self.intern(TyKind::Bool);
        let answer = self.constant(ConstKind::Int(answer.into()), bool_ty);
        self.set(result, Value::Use(answer));
        self.exit(Exit::Return);
    }

    /// Goes on where the two parts are equal, and gives back how they compare
    /// where they are not.
    fn compare_part(&mut self, how: Compare, a: PlaceId, b: PlaceId) {
        if self.db.types.kind(self.ty(a)) == TyKind::Void {
            return;
        }
        let same = self.test(Compare::Eq, a, b);
        let (yes, no) = (self.b.block(), self.b.block());
        self.switch(same, &[(1, yes)], no);
        self.b.begin(no);
        match how {
            Compare::Eq => self.answer(false),
            Compare::Ne => self.answer(true),
            _ => {
                let result = self.result();
                let found = self.test(how, a, b);
                self.set(result, Value::Use(found));
                self.exit(Exit::Return);
            }
        }
        self.b.begin(yes);
    }

    /// `a how b`, by the operator of their type.
    fn test(&mut self, how: Compare, a: PlaceId, b: PlaceId) -> Operand {
        let ty = self.ty(a);
        let bool_ty = self.intern(TyKind::Bool);
        let to = match self.db.types.kind(ty) {
            TyKind::Void | TyKind::Never => {
                return self.constant(ConstKind::Int(holds_when_equal(how).into()), bool_ty);
            }
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int { .. }
            | TyKind::Size { .. }
            | TyKind::Float { .. }
            | TyKind::Pattern { .. }
            | TyKind::Raw { .. } => {
                let value = Value::Binary(BinOp::Compare(how), Operand::Copy(a), Operand::Copy(b));
                self.hold(value, bool_ty)
            }
            TyKind::Str | TyKind::Slice(_) | TyKind::Array(..) | TyKind::Record { .. } => {
                let args = [a, b].map(|place| self.borrow(false, place));
                let to = self.temp(bool_ty);
                self.call(to, Callee::Compare { how, ty }, &args);
                to
            }
            _ if matches!(how, Compare::Eq | Compare::Ne) => {
                let args = [a, b].map(|place| self.borrow(false, place));
                let to = self.temp(bool_ty);
                match self.trait_method("Eq", ty) {
                    Some(method) => self.call(to, Callee::Fn(method), &args),
                    None => self.exit(Exit::Unreachable),
                }
                match how {
                    Compare::Ne => self.hold(Value::Unary(UnOp::Not, Operand::Copy(to)), bool_ty),
                    _ => to,
                }
            }
            _ => return self.test_order(how, a, b),
        };
        Operand::Copy(to)
    }

    /// `a how b`, by `Ord::cmp`, where `how` is neither `==` nor `!=`.
    fn test_order(&mut self, how: Compare, a: PlaceId, b: PlaceId) -> Operand {
        let bool_ty = self.intern(TyKind::Bool);
        let order = self.order(a, b);
        let ty = self.ty(order);
        let (tag_ty, tags) = tags(self.db, ty);
        let tag = Operand::Copy(self.hold(Value::Tag(order), tag_ty));
        // `Ordering` is `less`, `equal`, and `greater`.
        let (how, index) = match how {
            Compare::Lt => (Compare::Eq, 0),
            Compare::Le => (Compare::Ne, 2),
            Compare::Gt => (Compare::Eq, 2),
            _ => (Compare::Ne, 0),
        };
        let wanted = self.constant(ConstKind::Int(tags[index]), tag_ty);
        Operand::Copy(self.hold(Value::Binary(BinOp::Compare(how), tag, wanted), bool_ty))
    }

    /// Whether two values of `ty` are equal exactly when their bytes are. A float is not, and
    /// the bytes of a pointer are not known at compile time.
    fn is_its_bytes(&mut self, ty: TyId) -> bool {
        match self.db.types.kind(ty) {
            TyKind::Bool | TyKind::Char | TyKind::Size { .. } => true,
            TyKind::Int { bits, .. } => matches!(bits, 8 | 16 | 32 | 64 | 128),
            TyKind::Pattern { base, .. } => self.is_its_bytes(base),
            _ => false,
        }
    }

    /// The `Ordering` of the two, by `Ord::cmp`.
    fn order(&mut self, a: PlaceId, b: PlaceId) -> PlaceId {
        let ty = self.ty(a);
        let args = [a, b].map(|place| self.borrow(false, place));
        let ordering = self.db.core_def("Ordering").expect("`Ord` names it");
        let ordering = self.intern(TyKind::Named { def: ordering, args: List::EMPTY });
        let to = self.temp(ordering);
        match self.trait_method("Ord", ty) {
            Some(method) => self.call(to, Callee::Fn(method), &args),
            None => self.exit(Exit::Unreachable),
        }
        to
    }

    // ---------------------------------------------------------------------
    // Methods of traits

    fn method(mut self, of: FnRef) -> Body {
        let ty = first(self.db, of);
        let parent = self.db.def(of.def).parent.expect("a method is in a trait");
        let name = self.db.core_name(parent).unwrap_or_default().to_string();
        let result = self.result();
        let binary = |op: BinOp, this: &mut Self| {
            let (a, b) = (this.param(0), this.param(1));
            this.set(result, Value::Binary(op, Operand::Copy(a), Operand::Copy(b)));
        };
        match name.as_str() {
            "Add" => binary(BinOp::Add(Mode::Checked), &mut self),
            "Sub" => binary(BinOp::Sub(Mode::Checked), &mut self),
            "Mul" => binary(BinOp::Mul(Mode::Checked), &mut self),
            "Div" => binary(BinOp::Div(Mode::Checked), &mut self),
            "Rem" => binary(BinOp::Rem(Mode::Checked), &mut self),
            "Shl" => binary(BinOp::Shl(Mode::Checked), &mut self),
            "Shr" => binary(BinOp::Shr(Mode::Checked), &mut self),
            "BitAnd" => binary(BinOp::BitAnd, &mut self),
            "BitOr" => binary(BinOp::BitOr, &mut self),
            "BitXor" => binary(BinOp::BitXor, &mut self),
            "Neg" | "BitNot" => {
                let op = if name == "Neg" { UnOp::Neg(Mode::Checked) } else { UnOp::Not };
                let own = self.param(0);
                self.set(result, Value::Unary(op, Operand::Copy(own)));
            }
            "Ord" => return self.cmp(ty),
            "Clone" => return self.clone(ty),
            "Default" => return self.default(ty),
            "Hash" => return self.hash(of, ty),
            "Debug" => return self.debug(ty),
            "Call" | "CallMut" | "CallOnce" => return self.call_trait(ty, CallKind::of_trait(&name)),
            // No other trait of the compiler has a method.
            _ => {
                self.exit(Exit::Unreachable);
                return self.finish();
            }
        }
        self.finish_return()
    }

    /// Gives the variant `index` of `Ordering` back.
    fn answer_order(&mut self, index: u32) {
        let result = self.result();
        let payload = self.void();
        self.set(result, Value::Variant { index, payload });
        self.exit(Exit::Return);
    }

    fn cmp(mut self, ty: TyId) -> Body {
        let (a, b) = (self.param(0), self.param(1));
        let (a, b) = (self.part(a, Step::Deref, ty), self.part(b, Step::Deref, ty));
        let held = self.db.held(ty);
        match self.db.types.kind(ty) {
            TyKind::Record { union: false, .. } => {
                for (index, &own) in held.iter().enumerate() {
                    let part = |this: &mut Self, of| this.part(of, Step::Field(index as u32), own);
                    let (a, b) = (part(&mut self, a), part(&mut self, b));
                    self.order_part(a, b);
                }
                self.answer_order(1);
            }
            TyKind::Record { union: true, .. } => {
                self.same_variant(a, b, |this, _, lhs, rhs| this.answer_numbers(lhs, rhs));
                self.variants(a, |this, index| {
                    let own = held[index as usize];
                    let part = |this: &mut Self, of| this.part(of, Step::Payload(index), own);
                    let (a, b) = (part(this, a), part(this, b));
                    this.order_part(a, b);
                    this.answer_order(1);
                });
            }
            _ => self.answer_numbers(Operand::Copy(a), Operand::Copy(b)),
        }
        self.finish()
    }

    /// Gives the order of two numbers back.
    fn answer_numbers(&mut self, a: Operand, b: Operand) {
        let bool_ty = self.intern(TyKind::Bool);
        for (how, index) in [(Compare::Lt, 0), (Compare::Eq, 1)] {
            let holds = self.read(Value::Binary(BinOp::Compare(how), a, b), bool_ty);
            let (yes, no) = (self.b.block(), self.b.block());
            self.switch(holds, &[(1, yes)], no);
            self.b.begin(yes);
            self.answer_order(index);
            self.b.begin(no);
        }
        self.answer_order(2);
    }

    /// Goes on where the two parts are equal, and gives back their order where
    /// they are not.
    fn order_part(&mut self, a: PlaceId, b: PlaceId) {
        if self.db.types.kind(self.ty(a)) == TyKind::Void {
            return;
        }
        let order = self.order(a, b);
        let ty = self.ty(order);
        let (tag_ty, tags) = tags(self.db, ty);
        let tag = Operand::Copy(self.hold(Value::Tag(order), tag_ty));
        let (same, differ) = (self.b.block(), self.b.block());
        self.switch(tag, &[(tags[1], same)], differ);
        self.b.begin(differ);
        let result = self.result();
        self.set(result, Value::Use(Operand::Copy(order)));
        self.exit(Exit::Return);
        self.b.begin(same);
    }

    fn clone(mut self, ty: TyId) -> Body {
        let own = self.param(0);
        let own = self.part(own, Step::Deref, ty);
        let result = self.result();
        let held = self.db.held(ty);
        match self.db.types.kind(ty) {
            TyKind::Record { union: true, .. } => {
                self.variants(own, |this, index| {
                    let payload = this.part(own, Step::Payload(index), held[index as usize]);
                    let payload = this.cloned(payload);
                    this.set(result, Value::Variant { index, payload });
                    this.exit(Exit::Return);
                });
                return self.finish();
            }
            TyKind::Record { .. } | TyKind::Closure { .. } => {
                let mut parts = Vec::with_capacity(held.len());
                for (index, &part) in held.iter().enumerate() {
                    let part = self.part(own, Step::Field(index as u32), part);
                    parts.push(self.cloned(part));
                }
                self.build(result, &parts);
            }
            _ => self.set(result, Value::Use(Operand::Copy(own))),
        }
        self.finish_return()
    }

    fn build(&mut self, to: PlaceId, parts: &[Operand]) {
        let parts = self.b.lists().operands.alloc(parts);
        self.set(to, Value::Build(parts));
    }

    /// What `Clone::clone` of the value in `place` gives.
    fn cloned(&mut self, place: PlaceId) -> Operand {
        let ty = self.ty(place);
        if self.db.types.kind(ty) == TyKind::Void {
            return self.void();
        }
        let to = self.temp(ty);
        let own = self.borrow(false, place);
        match self.trait_method("Clone", ty) {
            Some(method) => self.call(to, Callee::Fn(method), &[own]),
            None => self.exit(Exit::Unreachable),
        }
        Operand::Move(to)
    }

    fn default(mut self, ty: TyId) -> Body {
        let result = self.result();
        let TyKind::Record { .. } = self.db.types.kind(ty) else {
            let zero = self.constant(ConstKind::Int(0), ty);
            self.set(result, Value::Use(zero));
            return self.finish_return();
        };
        let held = self.db.held(ty);
        let mut parts = Vec::with_capacity(held.len());
        for &own in held.iter() {
            if self.db.types.kind(own) == TyKind::Void {
                parts.push(self.void());
                continue;
            }
            let to = self.temp(own);
            match self.trait_method("Default", own) {
                Some(method) => self.call(to, Callee::Fn(method), &[]),
                None => self.exit(Exit::Unreachable),
            }
            parts.push(Operand::Move(to));
        }
        self.build(result, &parts);
        self.finish_return()
    }

    /// Writes what `==` compares to the hasher (spec 6.5.7).
    fn hash(mut self, of: FnRef, ty: TyId) -> Body {
        let own = self.param(0);
        let own = self.part(own, Step::Deref, ty);
        let result = self.result();
        let void = self.void();
        self.set(result, Value::Use(void));
        let held = self.db.held(ty);
        match self.db.types.kind(ty) {
            TyKind::Record { union: true, .. } => {
                let (tag_ty, _) = tags(self.db, ty);
                let tag = Operand::Copy(self.hold(Value::Tag(own), tag_ty));
                self.hash_number(of, tag);
                self.variants(own, |this, index| {
                    let payload = this.part(own, Step::Payload(index), held[index as usize]);
                    this.hash_part(of, payload);
                    this.exit(Exit::Return);
                });
                return self.finish();
            }
            TyKind::Record { .. } => {
                for (index, &part) in held.iter().enumerate() {
                    let part = self.part(own, Step::Field(index as u32), part);
                    self.hash_part(of, part);
                }
            }
            _ => self.hash_number(of, Operand::Copy(own)),
        }
        self.finish_return()
    }

    /// `Hasher::write(h, number as u64)`
    fn hash_number(&mut self, of: FnRef, number: Operand) {
        let u64_ty = self.intern(TyKind::Int { signed: false, bits: 64 });
        let word = self.read(Value::Convert(Convert::Number, number), u64_ty);
        let hasher = self.lend(1);
        let (result, hasher_ty) = (self.result(), self.db.types.at(of.args, of.args.len() - 1));
        let Arg::Ty(hasher_ty) = hasher_ty else { return };
        if let Some(method) = self.named_method("Hasher", "write", hasher_ty) {
            self.call(result, Callee::Fn(method), &[hasher, word]);
        }
    }

    fn named_method(&mut self, of: &str, name: &str, ty: TyId) -> Option<FnRef> {
        let def = self.db.core_def(of)?;
        let name = self.db.interner.intern(name);
        let method = self.db.member(def, name, DefKind::Fn)?;
        Some(FnRef {
            def: method,
            args: self.db.types.list_of(&[Arg::Ty(ty)]),
        })
    }

    /// What the `&mut` in this parameter refers to, borrowed for one call.
    fn lend(&mut self, param: usize) -> Operand {
        let own = self.param(param);
        let TyKind::Ref { to, .. } = self.db.types.kind(self.ty(own)) else {
            unreachable!("it is a `&mut`");
        };
        let place = self.part(own, Step::Deref, to);
        self.borrow(true, place)
    }

    fn hash_part(&mut self, of: FnRef, place: PlaceId) {
        let ty = self.ty(place);
        if self.db.types.kind(ty) == TyKind::Void {
            return;
        }
        let (own, hasher, result) = (self.borrow(false, place), self.lend(1), self.result());
        let mut args = self.db.types.list(of.args).to_vec();
        args[0] = Arg::Ty(ty);
        let method = FnRef { def: of.def, args: self.db.types.list_of(&args) };
        self.call(result, Callee::Fn(method), &[own, hasher]);
    }

    // ---------------------------------------------------------------------
    // Debug

    /// The text that `core::format` is given to write (spec 11.3.22 to 11.3.26).
    fn debug(mut self, ty: TyId) -> Body {
        let own = self.param(0);
        let own = self.part(own, Step::Deref, ty);
        let parts = named_parts(self.db, ty);
        match self.db.types.kind(ty) {
            TyKind::Fn { .. } | TyKind::FnDef { .. } => self.debug_text("<fn>"),
            TyKind::Closure { .. } => self.debug_text("<closure>"),
            TyKind::Record { union: true, .. } => {
                self.variants(own, |this, index| {
                    let (name, ty) = parts[index as usize];
                    let name = this.db.show_field(name);
                    if this.db.types.kind(ty) == TyKind::Void {
                        this.debug_text(&format!(".{name}"));
                    } else {
                        this.debug_text(&format!(".{{ {name}: "));
                        let payload = this.part(own, Step::Payload(index), ty);
                        this.debug_part(payload);
                        this.debug_text(" }");
                    }
                    this.exit(Exit::Return);
                });
                return self.finish();
            }
            _ if parts.is_empty() => self.debug_text(".{}"),
            _ => {
                for (index, &(name, ty)) in parts.iter().enumerate() {
                    let start = if index == 0 { ".{ " } else { ", " };
                    match name {
                        Field::Named(_) => {
                            let name = self.db.show_field(name);
                            self.debug_text(&format!("{start}{name}: "));
                        }
                        Field::Index(_) => self.debug_text(start),
                    }
                    let part = self.part(own, Step::Field(index as u32), ty);
                    self.debug_part(part);
                }
                self.debug_text(" }");
            }
        }
        self.finish_return()
    }

    /// Calls the function `name` of `core::format` with `given` and the formatter,
    /// and goes on where it succeeds.
    fn debug_call(&mut self, name: &str, args: List<Arg>, given: Operand) {
        let result = self.result();
        let Some(def) = self.db.core_path(&["format", name]) else {
            return self.exit(Exit::Unreachable);
        };
        let out = self.lend(1);
        self.call(result, Callee::Fn(FnRef { def, args }), &[given, out]);
        let ty = self.ty(result);
        let (tag_ty, tags) = tags(self.db, ty);
        let tag = Operand::Copy(self.hold(Value::Tag(result), tag_ty));
        let (go_on, failed) = (self.b.block(), self.b.block());
        self.switch(tag, &[(tags[0], go_on)], failed);
        self.b.begin(failed);
        self.exit(Exit::Return);
        self.b.begin(go_on);
    }

    fn debug_text(&mut self, text: &str) {
        let text = self.db.interner.intern(text);
        let str_ty = self.intern(TyKind::Str);
        let ty = reference(self.db, false, str_ty);
        let text = self.constant(ConstKind::Str(text), ty);
        self.debug_call("debug_text", List::EMPTY, text);
    }

    fn debug_part(&mut self, place: PlaceId) {
        let ty = self.ty(place);
        let own = self.borrow(false, place);
        let args = self.db.types.list_of(&[Arg::Ty(ty)]);
        self.debug_call("debug_part", args, own);
    }

    // ---------------------------------------------------------------------
    // Calls

    /// The fields of the tuple in `place`, moved out.
    fn spread(&mut self, place: PlaceId) -> Vec<Operand> {
        let ty = self.ty(place);
        let held = self.db.held(ty);
        let mut out = Vec::with_capacity(held.len());
        for (index, &part) in held.iter().enumerate() {
            out.push(Operand::Move(self.part(place, Step::Field(index as u32), part)));
        }
        out
    }

    /// A method of a call trait, for a function or a closure, or for a type that
    /// has it because of a stronger one (spec 10.14.4).
    fn call_trait(mut self, ty: TyId, kind: CallKind) -> Body {
        let (own, tuple, result) = (self.param(0), self.param(1), self.result());
        if signature_of(self.db, ty).is_some() {
            let mut args = vec![Operand::Move(own)];
            args.extend(self.spread(tuple));
            self.call(result, Callee::Value { ty, kind }, &args);
            return self.finish_return();
        }
        let stronger = match kind {
            CallKind::CallOnce => CallKind::CallMut,
            _ => CallKind::Call,
        };
        let tuple_ty = self.ty(tuple);
        let params = self.db.held(tuple_ty);
        let params = self.db.types.list_of(&params);
        let Some(method) = call_method(self.db, ty, stronger, params) else {
            self.exit(Exit::Unreachable);
            return self.finish();
        };
        let borrowed = match kind {
            CallKind::CallOnce => own,
            _ => self.part(own, Step::Deref, ty),
        };
        let own_ref = self.borrow(stronger == CallKind::CallMut, borrowed);
        self.call(result, Callee::Fn(method), &[own_ref, Operand::Move(tuple)]);
        self.end_callee(ty, kind);
        self.finish_return()
    }

    /// Drops the callee, the first parameter, when it was given to the call.
    fn end_callee(&mut self, ty: TyId, kind: CallKind) {
        if (kind == CallKind::CallOnce) && self.db.drops(ty) {
            let own = self.param(0);
            self.drop(&[Part::Value(own)]);
        }
    }

    fn call_value(mut self, ty: TyId, kind: CallKind, params: List<TyId>) -> Body {
        let (own, result) = (self.param(0), self.result());
        let given: Vec<PlaceId> = (0..params.len()).map(|index| self.param(index + 1)).collect();
        let given: Vec<Operand> = given.into_iter().map(Operand::Move).collect();
        if let TyKind::Closure { id, .. } = self.db.types.kind(ty) {
            // Its body takes it behind a reference.
            let inner = closure_kind(self.db, id);
            let mut args = vec![self.borrow(inner == CallKind::CallMut, own)];
            args.extend(given);
            self.call(result, Callee::Value { ty, kind: inner }, &args);
            self.end_callee(ty, kind);
            return self.finish_return();
        }
        if let TyKind::FnDef { def, args } = self.db.types.kind(ty) {
            self.call(result, Callee::Fn(FnRef { def, args }), &given);
            return self.finish_return();
        }
        let Some(method) = call_method(self.db, ty, kind, params) else {
            self.exit(Exit::Unreachable);
            return self.finish();
        };
        let tuple = traits::call_args(self.db, params);
        let Arg::Ty(tuple_ty) = self.db.types.at(tuple, 0) else { unreachable!("it is a tuple") };
        let tuple = self.temp(tuple_ty);
        self.build(tuple, &given);
        self.call(result, Callee::Fn(method), &[Operand::Move(own), Operand::Move(tuple)]);
        self.finish_return()
    }

    fn function(mut self, ty: TyId) -> Body {
        let count = self.b.body().params;
        let (own, result) = (self.temp(ty), self.result());
        self.build(own, &[]);
        let kind = match self.db.types.kind(ty) {
            TyKind::Closure { id, .. } => closure_kind(self.db, id),
            _ => CallKind::Call,
        };
        let mut args = vec![match kind {
            CallKind::CallOnce => Operand::Move(own),
            _ => self.borrow(kind == CallKind::CallMut, own),
        }];
        for index in 0..count {
            args.push(Operand::Move(self.param(index)));
        }
        self.call(result, Callee::Value { ty, kind }, &args);
        self.finish_return()
    }

    // ---------------------------------------------------------------------
    // What a union holds

    fn tag(mut self, ty: TyId, parts: &[(Field, TyId)], ret: TyId) -> Body {
        let own = self.param(0);
        let own = self.part(own, Step::Deref, ty);
        let result = self.result();
        let is_name = matches!(self.db.types.kind(ret), TyKind::Ref { .. });
        self.variants(own, |this, index| {
            let value = if is_name {
                let name = this.db.show_field(parts[index as usize].0);
                let name = this.db.interner.intern(&name);
                Value::Use(this.constant(ConstKind::Str(name), ret))
            } else {
                Value::Variant { index, payload: this.void() }
            };
            this.set(result, value);
            this.exit(Exit::Return);
        });
        self.finish()
    }

    fn destruct(mut self, ty: TyId) -> Body {
        let (own, result) = (self.param(0), self.result());
        let held = self.db.held(ty);
        if is_union(self.db, ty) {
            self.variants(own, |this, index| {
                let payload = held[index as usize];
                let payload = match this.db.types.kind(payload) {
                    TyKind::Void => this.void(),
                    _ => Operand::Move(this.part(own, Step::Payload(index), payload)),
                };
                this.set(result, Value::Variant { index, payload });
                this.exit(Exit::Return);
            });
            return self.finish();
        }
        let parts = self.spread(own);
        self.build(result, &parts);
        self.finish_return()
    }
}

/// Whether the comparison holds of two equal values.
fn holds_when_equal(how: Compare) -> bool {
    matches!(how, Compare::Eq | Compare::Le | Compare::Ge)
}
