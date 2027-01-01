//! Takes a function of the program, with its arguments, over to the second program, that of the
//! shaders.
//!
//! Both have the same files, and the same number for each definition that a file has. Whatever
//! else has a number, as a type or an instance does, was given it by one of them. So `Reader`
//! writes a function down by what it is made of, with the program, and `Maker` makes it again
//! from that, with the other. A value is written down by its parts, since the two keep it
//! differently: a `usize` has 4 bytes in a shader.

use std::rc::Rc;

use hex_syntax::{ast::ExprId, list::List};

use crate::{
    bodies::tree::FnRef,
    db::Db,
    eval::{
        DataId, Pointer, Spot, To,
        info::{Form, Info, info},
    },
    mir::instance::{Code, Glue},
    resolve::DefId,
    types::{
        layout::Tag,
        ty::{self, ClosureId, Field, FnMarks, TyId, TyKind, ValueId},
        value,
    },
};

/// Why something cannot be taken over, for the end of a message.
pub type Why = String;

/// A function, by what it is made of
#[derive(Clone, Debug)]
pub enum Function {
    Declared {
        def: DefId,
        args: Vec<Arg>,
    },
    Closure(Box<Closure>),
    /// A closure as a function without it, by the type of the closure
    Alone(Box<Ty>),
}

#[derive(Clone, Debug)]
pub struct Closure {
    /// The function that it is in, with all its arguments
    around: (DefId, Vec<Arg>),
    expr: ExprId,
    /// How many before it are written at the same place: one for each item of a `comptime for`
    before: usize,
}

#[derive(Clone, Debug)]
pub enum Arg {
    Ty(Ty),
    Value(Value),
    Origin,
}

#[derive(Clone, Debug)]
pub enum Value {
    Number(i128),
    Held(Box<Ty>, Box<Held>),
}

/// A value of a type that has more than numbers
#[derive(Clone, Debug)]
pub enum Held {
    Nothing,
    Number {
        bits: u64,
        signed: bool,
    },
    /// Those of a struct or an array, in order
    Parts(Vec<Held>),
    Variant(u32, Box<Held>),
    /// What a pointer is to
    Behind(Box<Held>),
    /// What a pointer with a length is to
    Slice(Vec<Held>),
    Text(Vec<u8>),
    Function(Function),
}

#[derive(Clone, Debug)]
pub enum Ty {
    /// One that is made of no other
    Plain(TyKind),
    Ref {
        mutable: bool,
        to: Box<Ty>,
    },
    Raw {
        mutable: bool,
        to: Box<Ty>,
    },
    Own(Box<Ty>),
    Array(Box<Ty>, Value),
    Slice(Box<Ty>),
    Simd(Box<Ty>, Value),
    Pattern(Box<Ty>, Vec<(Value, Value)>),
    Fn {
        marks: FnMarks,
        params: Vec<Ty>,
        ret: Box<Ty>,
    },
    Named(DefId, Vec<Arg>),
    Record {
        union: bool,
        fields: Vec<(Field, Ty)>,
    },
    Closure(Box<Closure>),
    FnDef(DefId, Vec<Arg>),
}

// -------------------------------------------------------------------------
// The first half: written down with the program

/// Reads what the program has.
pub struct Reader<'a>(pub &'a mut Db);

impl Reader<'_> {
    pub fn function(&mut self, code: Code) -> Result<Function, Why> {
        Ok(match code {
            Code::Fn(of) => {
                let (def, args) = self.declared(of)?;
                Function::Declared { def, args }
            }
            Code::Closure { id, args } => Function::Closure(self.closure(id, args)?),
            Code::Glue(Glue::Function(ty)) => Function::Alone(Box::new(self.ty(ty)?)),
            Code::Computed { .. } | Code::Glue(_) => return Err("it is no function".to_string()),
        })
    }

    /// `of` with all its arguments, also those that were filled in already (`made`).
    fn declared(&mut self, of: FnRef) -> Result<(DefId, Vec<Arg>), Why> {
        let declared = self.0.declared_as(of.def);
        let args = match declared.def == of.def {
            true => of.args,
            false => {
                let subst = self.0.member_subst(of.def, of.args);
                self.0.put_in(&subst, declared.args)
            }
        };
        Ok((declared.def, self.args(args)?))
    }

    fn closure(&mut self, id: ClosureId, args: List<ty::Arg>) -> Result<Box<Closure>, Why> {
        let env = self.0.env_of(self.0.closures[id.0 as usize].def);
        let args = self.0.types.without_carried(args);
        let around = self.declared(FnRef { def: env, args })?;
        let mut before = 0;
        let Some(expr) = expr_of(self.0, id) else {
            return Err("a closure in it has an error".to_string());
        };
        for number in 0..id.0 {
            let own = ClosureId(number);
            before += usize::from(
                self.0.env_of(self.0.closures[number as usize].def) == env && expr_of(self.0, own) == Some(expr),
            );
        }
        Ok(Box::new(Closure { around, expr, before }))
    }

    fn args(&mut self, args: List<ty::Arg>) -> Result<Vec<Arg>, Why> {
        let args = self.0.types.list(args).to_vec();
        args.into_iter()
            .map(|arg| {
                Ok(match arg {
                    ty::Arg::Ty(ty) => Arg::Ty(self.ty(ty)?),
                    ty::Arg::Value(value) => Arg::Value(self.value(value)?),
                    ty::Arg::Origin(_) => Arg::Origin,
                })
            })
            .collect()
    }

    fn boxed(&mut self, ty: TyId) -> Result<Box<Ty>, Why> {
        self.ty(ty).map(Box::new)
    }

    fn ty(&mut self, ty: TyId) -> Result<Ty, Why> {
        Ok(match self.0.types.kind(ty) {
            kind @ (TyKind::Bool
            | TyKind::Char
            | TyKind::Void
            | TyKind::Never
            | TyKind::Str
            | TyKind::Int { .. }
            | TyKind::Size { .. }
            | TyKind::Float { .. }) => Ty::Plain(kind),
            TyKind::Ref { mutable, to, .. } => Ty::Ref { mutable, to: self.boxed(to)? },
            TyKind::Raw { mutable, to } => Ty::Raw { mutable, to: self.boxed(to)? },
            TyKind::Own(to) => Ty::Own(self.boxed(to)?),
            TyKind::Array(elem, len) => Ty::Array(self.boxed(elem)?, self.value(len)?),
            TyKind::Slice(elem) => Ty::Slice(self.boxed(elem)?),
            TyKind::Simd(lane, len) => Ty::Simd(self.boxed(lane)?, self.value(len)?),
            TyKind::Pattern { base, set } => {
                let ranges = self.0.types.list(set).to_vec();
                let ranges: Result<_, Why> = ranges
                    .into_iter()
                    .map(|(start, end)| Ok((self.value(start)?, self.value(end)?)))
                    .collect();
                Ty::Pattern(self.boxed(base)?, ranges?)
            }
            TyKind::Fn { marks, params, ret } => {
                let params = self.0.types.list(params).to_vec();
                let params: Result<_, Why> = params.into_iter().map(|ty| self.ty(ty)).collect();
                Ty::Fn { marks, params: params?, ret: self.boxed(ret)? }
            }
            TyKind::Named { def, args } => Ty::Named(def, self.args(args)?),
            TyKind::Record { union, fields } => {
                let fields = self.0.types.list(fields).to_vec();
                let fields: Result<_, Why> = fields.into_iter().map(|(name, ty)| Ok((name, self.ty(ty)?))).collect();
                Ty::Record { union, fields: fields? }
            }
            TyKind::Closure { id, args } => Ty::Closure(self.closure(id, args)?),
            TyKind::FnDef { def, args } => {
                let (def, args) = self.declared(FnRef { def, args })?;
                Ty::FnDef(def, args)
            }
            TyKind::Module
            | TyKind::Any { .. }
            | TyKind::Type(_)
            | TyKind::Param(_)
            | TyKind::Assoc { .. }
            | TyKind::Opaque { .. }
            | TyKind::Call { .. }
            | TyKind::Carried(_)
            | TyKind::Var { .. }
            | TyKind::Error(_) => {
                return Err(format!(
                    "it is given the type `{}`, which no shader has",
                    self.0.show(ty)
                ));
            }
        })
    }

    fn value(&mut self, value: ValueId) -> Result<Value, Why> {
        let known = self.0.types.value(value);
        if let Some(number) = known.as_constant() {
            return Ok(Value::Number(number));
        }
        let Some(data) = known.as_data() else {
            return Err(format!(
                "it is given `{}`, which is not known",
                self.0.show_value(value)
            ));
        };
        let ty = self.0.type_of_data(data);
        let own = known_ty(self.0, ty)?;
        Ok(Value::Held(self.boxed(ty)?, Box::new(self.held(data.into(), &own)?)))
    }

    /// The value at `spot`, of the type of `own`
    fn held(&mut self, spot: Spot, own: &Info) -> Result<Held, Why> {
        Ok(match &own.form {
            _ if own.size == 0 => Held::Nothing,
            &Form::Int { signed, .. } => Held::Number {
                bits: self.0.number_at(spot, own.size as usize),
                signed,
            },
            Form::Bool | Form::Char | Form::Float | Form::Packed(_) => Held::Number {
                bits: self.0.number_at(spot, own.size as usize),
                signed: false,
            },
            Form::Struct => {
                let held = self.0.held(own.ty);
                let mut parts = Vec::with_capacity(held.len());
                for (index, &part) in held.iter().enumerate() {
                    let part = known_ty(self.0, part)?;
                    parts.push(self.held(spot.plus(own.offset(index as u32)), &part)?);
                }
                Held::Parts(parts)
            }
            Form::Union(_) => {
                let Some((variant, spot, part)) = self.0.variant_at(spot, own.ty) else {
                    return Err("it is given an open union with a value that has no name".to_string());
                };
                let part = known_ty(self.0, part)?;
                Held::Variant(variant, Box::new(self.held(spot, &part)?))
            }
            Form::Array { elem, len } | Form::Vector { lane: elem, len } => Held::Parts(self.all(spot, elem, *len)?),
            &Form::Thin(behind) => {
                let (spot, _) = self.0.behind(spot);
                let behind = known_ty(self.0, behind)?;
                Held::Behind(Box::new(self.held(spot, &behind)?))
            }
            &Form::Wide(behind) => {
                let (spot, len) = self.0.behind(spot);
                match &known_ty(self.0, behind)?.form {
                    Form::Slice(elem) => Held::Slice(self.all(spot, elem, len)?),
                    _ => Held::Text((0..len).map(|at| self.0.number_at(spot.plus(at), 1) as u8).collect()),
                }
            }
            Form::Fn => match self.0.code_at(spot) {
                Some(code) => Held::Function(self.function(code)?),
                None => return Err("it is given a function that is not written in Hexlang".to_string()),
            },
            _ => return Err(format!("it is given a `{}`", self.0.show(own.ty))),
        })
    }

    fn all(&mut self, first: Spot, elem: &Info, count: u64) -> Result<Vec<Held>, Why> {
        (0..count)
            .map(|index| self.held(first.plus(index * elem.size), elem))
            .collect()
    }
}

/// Where the closure `id` is written
fn expr_of(db: &mut Db, id: ClosureId) -> Option<ExprId> {
    let body = db.body(db.closures[id.0 as usize].def);
    let found = body.closures.iter().find(|own| own.id == id);
    found.map(|own| own.expr)
}

/// What is known of `ty`, a type that has a value
pub fn known_ty(db: &mut Db, ty: TyId) -> Result<Rc<Info>, Why> {
    info(db, ty).map_err(|_| format!("there is no value of the type `{}`", db.show(ty)))
}

// -------------------------------------------------------------------------
// The second half: made again with the program of the shaders

/// Makes what was written down.
pub struct Maker<'a>(pub &'a mut Db);

impl Maker<'_> {
    pub fn function(&mut self, function: &Function) -> Result<Code, Why> {
        Ok(match function {
            Function::Declared { def, args } => Code::Fn(FnRef { def: *def, args: self.args(args)? }),
            Function::Closure(closure) => {
                let (id, args) = self.closure(closure)?;
                Code::Closure { id, args }
            }
            Function::Alone(ty) => Code::Glue(Glue::Function(self.ty(ty)?)),
        })
    }

    fn closure(&mut self, closure: &Closure) -> Result<(ClosureId, List<ty::Arg>), Why> {
        let args = self.args(&closure.around.1)?;
        let around = self.0.solid(FnRef { def: closure.around.0, args });
        self.0.body(around.def);
        let mut before = closure.before;
        for number in 0..self.0.closures.len() {
            let id = ClosureId(number as u32);
            let is_same = (self.0.env_of(self.0.closures[number].def) == around.def)
                && (expr_of(self.0, id) == Some(closure.expr));
            match is_same {
                true if before == 0 => return Ok((id, around.args)),
                true => before -= 1,
                false => {}
            }
        }
        Err("a closure in it is only there when `core::target::ARCH` is that of the program".to_string())
    }

    fn args(&mut self, args: &[Arg]) -> Result<List<ty::Arg>, Why> {
        let mut made = Vec::with_capacity(args.len());
        for arg in args {
            made.push(match arg {
                Arg::Ty(ty) => ty::Arg::Ty(self.ty(ty)?),
                Arg::Value(value) => ty::Arg::Value(self.value(value)?),
                Arg::Origin => ty::Arg::Origin(self.0.types.erased),
            });
        }
        Ok(self.0.types.list_of(&made))
    }

    fn ty(&mut self, ty: &Ty) -> Result<TyId, Why> {
        let kind = match ty {
            &Ty::Plain(kind) => kind,
            Ty::Ref { mutable, to } => TyKind::Ref {
                mutable: *mutable,
                origin: self.0.types.erased,
                to: self.ty(to)?,
            },
            Ty::Raw { mutable, to } => TyKind::Raw { mutable: *mutable, to: self.ty(to)? },
            Ty::Own(to) => TyKind::Own(self.ty(to)?),
            Ty::Array(elem, len) => TyKind::Array(self.ty(elem)?, self.value(len)?),
            Ty::Slice(elem) => TyKind::Slice(self.ty(elem)?),
            Ty::Simd(lane, len) => TyKind::Simd(self.ty(lane)?, self.value(len)?),
            Ty::Pattern(base, ranges) => {
                let mut made = Vec::with_capacity(ranges.len());
                for (start, end) in ranges {
                    made.push((self.value(start)?, self.value(end)?));
                }
                let base = self.ty(base)?;
                self.0.types.pattern(base, &made)
            }
            Ty::Fn { marks, params, ret } => {
                let params: Result<Vec<TyId>, Why> = params.iter().map(|ty| self.ty(ty)).collect();
                let params = self.0.types.list_of(&params?);
                TyKind::Fn { marks: *marks, params, ret: self.ty(ret)? }
            }
            Ty::Named(def, args) => TyKind::Named { def: *def, args: self.args(args)? },
            Ty::Record { union, fields } => {
                let mut made = Vec::with_capacity(fields.len());
                for (name, ty) in fields {
                    made.push((*name, self.ty(ty)?));
                }
                TyKind::Record { union: *union, fields: self.0.types.list_of(&made) }
            }
            Ty::Closure(closure) => {
                let (id, args) = self.closure(closure)?;
                TyKind::Closure { id, args }
            }
            Ty::FnDef(def, args) => TyKind::FnDef { def: *def, args: self.args(args)? },
        };
        Ok(self.0.types.intern(kind))
    }

    fn value(&mut self, value: &Value) -> Result<ValueId, Why> {
        let made = match value {
            &Value::Number(number) => value::Value::constant(number),
            Value::Held(ty, held) => {
                let ty = self.ty(ty)?;
                let own = known_ty(self.0, ty)?;
                let data = self.data(held, &own)?;
                match self.0.same_data(data, ty) {
                    Some(data) => value::Value::data(data),
                    None => return Err("a value in it has an error".to_string()),
                }
            }
        };
        Ok(self.0.types.intern_value(made))
    }

    /// Static data with the value `held`, which is of the type of `own`
    fn data(&mut self, held: &Held, own: &Info) -> Result<DataId, Why> {
        let data = self.0.new_data(own.size, own.align);
        self.put(held, own, data, 0)?;
        Ok(data)
    }

    /// Writes `held`, which is of the type of `own`, to `data` at `at`.
    fn put(&mut self, held: &Held, own: &Info, data: DataId, at: u64) -> Result<(), Why> {
        match (held, &own.form) {
            (Held::Nothing, _) => {}
            (&Held::Number { bits, signed }, _) => {
                if !fits(bits, signed, own.size) {
                    return Err("it is given a `usize` or an `isize` that takes more than 4 bytes".to_string());
                }
                self.0.put_number(data, at, own.size, bits);
            }
            (Held::Parts(parts), Form::Struct) => {
                let types = self.0.held(own.ty);
                for (index, (part, &ty)) in parts.iter().zip(types.iter()).enumerate() {
                    let ty = known_ty(self.0, ty)?;
                    self.put(part, &ty, data, at + own.offset(index as u32))?;
                }
            }
            (Held::Parts(parts), Form::Array { elem, .. } | Form::Vector { lane: elem, .. }) => {
                self.put_all(parts, elem, data, at)?;
            }
            (Held::Variant(variant, payload), Form::Union(tags)) => {
                let ty = self.0.held(own.ty)[*variant as usize];
                match own.layout.as_ref().and_then(|layout| layout.tag.as_ref()) {
                    Some(Tag::Stored { bytes, values }) if *bytes > 0 => {
                        self.0.put_number(data, at, *bytes, values[*variant as usize]);
                    }
                    Some(&Tag::Unused { offset, bytes, none }) if tags.none == *variant => {
                        self.0.put_number(data, at + offset, bytes, none);
                    }
                    _ => {}
                }
                let ty = known_ty(self.0, ty)?;
                self.put(payload, &ty, data, at + own.offset(*variant))?;
            }
            (Held::Behind(held), &Form::Thin(behind)) => {
                let behind = known_ty(self.0, behind)?;
                let pointer = match behind.size {
                    0 => Pointer::to(To::Nothing).plus(behind.align),
                    _ => Pointer::to(To::Data(self.data(held, &behind)?)),
                };
                self.0.put_pointer(data, at, pointer);
            }
            (Held::Slice(all), &Form::Wide(behind)) => {
                let behind = known_ty(self.0, behind)?;
                let Form::Slice(elem) = &behind.form else { return Err("a slice in it is none".to_string()) };
                let held = self.0.new_data(elem.size * (all.len() as u64), elem.align);
                self.put_all(all, elem, held, 0)?;
                self.put_wide(data, at, held, all.len());
            }
            (Held::Text(bytes), _) => {
                let held = self.0.new_data(bytes.len() as u64, 1);
                for (index, &byte) in bytes.iter().enumerate() {
                    self.0.put_number(held, index as u64, 1, byte.into());
                }
                self.put_wide(data, at, held, bytes.len());
            }
            (Held::Function(function), _) => {
                let code = self.function(function)?;
                let pointer = self.0.pointer_to_code(code);
                self.0.put_pointer(data, at, pointer);
            }
            _ => {
                return Err(format!(
                    "a `{}` in it has another form in a shader",
                    self.0.show(own.ty)
                ));
            }
        }
        Ok(())
    }

    fn put_all(&mut self, all: &[Held], elem: &Info, data: DataId, at: u64) -> Result<(), Why> {
        for (index, held) in all.iter().enumerate() {
            self.put(held, elem, data, at + (elem.size * (index as u64)))?;
        }
        Ok(())
    }

    /// Writes a pointer to `held`, with `len`, to `data` at `at`.
    fn put_wide(&mut self, data: DataId, at: u64, held: DataId, len: usize) {
        self.0.put_pointer(data, at, Pointer::to(To::Data(held)));
        let word = self.0.target().word_bytes();
        self.0.put_number(data, at + word, word, len as u64);
    }
}

/// Whether a number with these bits has a place in `size` bytes. One with a sign may have been read
/// with as many as it had, or with more.
fn fits(bits: u64, signed: bool, size: u64) -> bool {
    let out = 64 - (size * 8);
    let kept = (bits << out) >> out;
    (kept == bits) || (signed && ((((bits << out) as i64) >> out) as u64) == bits)
}
