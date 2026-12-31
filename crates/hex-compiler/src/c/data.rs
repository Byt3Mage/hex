//! Static data: what the interpreter computed, as bytes and pointers, and the
//! vtables.
//!
//! # A vtable
//!
//! It is a row of words: the drop of the type, or 0, its size, its alignment, and
//! the id of the type (`DROP` to `TYPE_ID` in the prelude), which is two words where
//! one has 32 bits. Then come the methods of the trait and of each trait that it
//! requires (`Writer::methods`), then the vtable for each of those traits, for a
//! pointer that goes to fewer traits.

use std::{fmt::Write, rc::Rc};

use hex_syntax::list::List;

use super::{Failed, Writer, quoted};
use crate::{
    bodies::tree::FnRef,
    db::Db,
    eval::{DataId, Pointer, To, Vtable},
    mir::instance::{self, Code, Glue, Target},
    resolve::{DefId, DefKind},
    types::{
        traits,
        ty::{Arg, TraitRefId, TyId, TyKind},
    },
};

/// One method in the vtable of a trait: of this trait, itself or one that it
/// requires, with these arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Method {
    pub of: DefId,
    pub args: List<Arg>,
    pub def: DefId,
}

impl Writer<'_> {
    // ---------------------------------------------------------------------
    // Values

    /// The address of static data.
    pub fn data(&mut self, id: DataId) -> Result<Rc<str>, Failed> {
        if let Some(known) = self.data.get(&id) {
            return Ok(known.clone());
        }
        let name: Rc<str> = format!("d{}", self.data.len()).into();
        self.data.insert(id, name.clone());
        let changes = self.db.data(id).changes();
        self.object(&name, id, changes, "static")?;
        Ok(name)
    }

    /// The static `def`, of the program or of a library outside it.
    pub fn static_data(&mut self, def: DefId) -> Result<Rc<str>, Failed> {
        if let Some(known) = self.statics.get(&def) {
            return Ok(known.clone());
        }
        let parent = self.db.def(def).parent;
        if parent.is_some_and(|parent| self.db.def(parent).kind == DefKind::Foreign) {
            return self.foreign_static(def);
        }
        let name: Rc<str> = format!("s{}_{}", self.statics.len(), self.db.name_of(def)).into();
        self.statics.insert(def, name.clone());
        let Some(id) = self.db.const_data(def) else {
            return Err(self.failed(format!("the value of `{}`", self.db.path(def))));
        };
        let changes = self.db.data(id).changes();
        let mut place = match self.symbol(def) {
            Some(name) => {
                self.symbols.insert(name);
                String::new()
            }
            None => "static".to_string(),
        };
        if self.db.has_attr(def, "thread_local") {
            self.has_thread_locals = true;
            place.push_str(" _Thread_local");
        }
        let section = self.section(def);
        if !section.is_empty() {
            place.push(' ');
            place.push_str(section.trim_end());
        }
        self.object(&name, id, changes, &place)?;
        Ok(name)
    }

    fn foreign_static(&mut self, def: DefId) -> Result<Rc<str>, Failed> {
        let name: Rc<str> = format!("s{}_{}", self.statics.len(), self.db.name_of(def)).into();
        let crate::types::items::ConstKind::Value { ty, .. } = self.db.const_item(def).kind else {
            return Err(self.failed(format!("the type of `{}`", self.db.path(def))));
        };
        let ty = self.db.types.erase(ty);
        let ty = self.shared_ty(ty)?;
        let symbol = self.db.name_of(def);
        let _ = writeln!(self.out.declared, "extern {ty} {name} SYMBOL(\"{symbol}\");");
        self.statics.insert(def, name.clone());
        self.link(def);
        Ok(name)
    }

    /// Writes the static data `id` as the variable `name`.
    fn object(&mut self, name: &str, id: DataId, changes: bool, place: &str) -> Result<(), Failed> {
        let mut pointers = Vec::new();
        for (at, pointer) in self.db.data(id).pointers().collect::<Vec<_>>() {
            pointers.push((at, self.pointer(pointer)?));
        }
        let data = self.db.data(id);
        let constant = if changes { "" } else { "const " };
        let align = data.align().max(1);
        let mut body = String::new();
        let mut fields = String::new();
        let mut done = 0;
        let add_bytes = |body: &mut String, fields: &mut String, from: usize, to: usize| {
            if from == to {
                return;
            }
            let _ = write!(fields, "u8 b{from}[{}]; ", to - from);
            let bytes = &data.bytes()[from..to];
            match bytes.iter().all(|&byte| byte == 0) {
                true => body.push_str("{0}, "),
                false => {
                    body.push_str(&quoted(bytes));
                    body.push_str(", ");
                }
            }
        };
        for (at, value) in pointers {
            add_bytes(&mut body, &mut fields, done, at);
            let _ = write!(fields, "P l{at}; ");
            let _ = write!(body, "{value}, ");
            done = at + (self.db.target().word_bytes() as usize);
        }
        add_bytes(&mut body, &mut fields, done, data.bytes().len());
        let ty = format!("struct __attribute__((packed, aligned({align}))) D_{name}");
        let _ = writeln!(self.out.declared, "{ty} {{ {fields} }};");
        let ty = format!("struct D_{name}");
        let is_shared = !place.contains("static");
        let extern_ = if is_shared { "extern " } else { "" };
        let _ = writeln!(self.out.declared, "{extern_}{place} {constant}{ty} {name};");
        let _ = writeln!(self.out.data, "{place} {constant}{ty} {name} = {{ {body} }};");
        Ok(())
    }

    /// `pointer`, which stays when the evaluation ends, as a constant of C.
    fn pointer(&mut self, pointer: Pointer) -> Result<String, Failed> {
        let base = match pointer.base.to() {
            To::Nothing => return Ok(format!("(P)(W){}ull", pointer.at)),
            To::Data(id) => format!("&{}", self.data(id)?),
            To::Static(def) => format!("&{}", self.static_data(def)?),
            To::Fn(code) => {
                let code = self.db.code(code);
                self.value_of_code(code)?.to_string()
            }
            To::Foreign(def) => self.foreign(def)?.to_string(),
            To::Vtable(id) => {
                let vtable = self.db.vtable(id);
                self.vtable(vtable)?.to_string()
            }
            To::Stack(_) | To::Heap(_) => {
                return Err(self.failed("a pointer to memory that ended".to_string()));
            }
        };
        Ok(match pointer.at {
            0 => format!("(P){base}"),
            at => format!("(P)((u8 *){base} + {at})"),
        })
    }

    /// `text` as a pointer to its bytes.
    pub fn text(&self, text: &str) -> String {
        format!("(P){}", quoted(text.as_bytes()))
    }

    // ---------------------------------------------------------------------
    // Vtables

    /// Every method in a vtable for the trait `of`, in order. A method that takes
    /// no object is in it too, as 0, so that a method has one place in all.
    fn methods(&mut self, of: TraitRefId, ty: TyId) -> Rc<[Method]> {
        if let Some(known) = self.methods.get(&of) {
            return known.clone();
        }
        let mut found = Vec::new();
        for each in self.required(of, ty) {
            for def in self.db.members(each.def) {
                if self.db.def(def).kind == DefKind::Fn {
                    found.push(Method { of: each.def, args: each.args, def });
                }
            }
        }
        let found: Rc<[Method]> = found.into();
        self.methods.insert(of, found.clone());
        found
    }

    /// The trait `of` and each that it requires of `ty`, with nothing that depends
    /// on where they are written.
    fn required(&mut self, of: TraitRefId, ty: TyId) -> Vec<crate::types::ty::TraitRef> {
        let of = self.db.types.list_of(&[of]);
        let mut all = traits::elaborate(self.db, None, of, ty);
        for each in &mut all {
            each.args = known_args(self.db, each.args);
        }
        all
    }

    /// How many words a vtable has before its methods
    fn first_method(&self) -> usize {
        3 + ((8 / self.db.target().word_bytes()) as usize)
    }

    /// The place of the method `of` of an `any(...)` of the type `ty`: which of
    /// its vtables, and which word.
    pub fn slot(&mut self, of: FnRef, ty: TyId) -> Result<(usize, usize), Failed> {
        let TyKind::Any { traits, .. } = self.db.types.kind(ty) else {
            return Err(self.failed("a call through a vtable of no `any(...)`".to_string()));
        };
        let parent = self.db.def(of.def).parent;
        let args = self.db.types.list(of.args)[1..].to_vec();
        for (index, id) in self.db.types.list(traits).to_vec().into_iter().enumerate() {
            let methods = self.methods(id, ty);
            let found = methods.iter().position(|method| {
                let own = self.db.types.list(method.args);
                (method.def == of.def) && (Some(method.of) == parent) && args.starts_with(own)
            });
            if let Some(found) = found {
                return Ok((index, self.first_method() + found));
            }
        }
        Err(self.failed(format!(
            "the method `{}` of a `{}`",
            self.db.name_of(of.def),
            self.db.show(ty)
        )))
    }

    /// The vtable of the traits `from`, by its index and the words to go through,
    /// that is one for `to`.
    pub fn upcast(
        &mut self,
        from: List<TraitRefId>,
        to: Option<TraitRefId>,
        ty: TyId,
    ) -> Option<(usize, Option<usize>)> {
        let from = self.db.types.list(from).to_vec();
        // The first words are the same in each.
        let Some(to) = to else { return Some((0, None)) };
        if let Some(index) = from.iter().position(|&own| own == to) {
            return Some((index, None));
        }
        let to = self.db.types.trait_ref(to);
        let to_args = known_args(self.db, to.args);
        for (index, own) in from.into_iter().enumerate() {
            let all = self.required(own, ty);
            if let Some(at) = all
                .iter()
                .position(|each| (each.def == to.def) && (each.args == to_args))
            {
                if at == 0 {
                    return Some((index, None));
                }
                return Some((index, Some(self.first_method() + self.methods(own, ty).len() + at)));
            }
        }
        None
    }

    pub fn vtable(&mut self, vtable: Vtable) -> Result<Rc<str>, Failed> {
        if let Some(known) = self.vtables.get(&vtable) {
            return Ok(known.clone());
        }
        let name: Rc<str> = format!("v{}", self.vtables.len()).into();
        self.vtables.insert(vtable, name.clone());
        let Vtable { ty, of } = vtable;
        let info = self.info(ty)?;
        let drop = match self.db.drops(ty) {
            true => self.code(Code::Glue(Glue::Drop(ty))).to_string(),
            false => "0".to_string(),
        };
        let id = self.db.type_id(ty);
        let mut words = vec![
            format!("(P){drop}"),
            format!("(P)(W){}ull", info.size),
            format!("(P)(W){}ull", info.align),
            format!("(P)(W){id}ull"),
        ];
        if words.len() < self.first_method() {
            words.push(format!("(P)(W){}ull", id >> 32));
        }
        if let Some(of) = of {
            for method in self.methods(of, ty).iter() {
                words.push(self.method(*method, ty)?);
            }
            for (index, each) in self.required(of, ty).into_iter().enumerate() {
                words.push(match index {
                    0 => format!("(P){name}"),
                    _ => {
                        let of = self.db.types.intern_trait_ref(each);
                        format!("(P){}", self.vtable(Vtable { ty, of: Some(of) })?)
                    }
                });
            }
        }
        let shown = self.db.show(ty).replace('\n', " ");
        let _ = writeln!(self.out.declared, "static const P {name}[{}];", words.len());
        let _ = writeln!(
            self.out.data,
            "static const P {name}[] = {{ {} }}; // {shown}",
            words.join(", ")
        );
        Ok(name)
    }

    /// What `method` is for `ty` in a vtable, or 0 where nothing calls it.
    fn method(&mut self, method: Method, ty: TyId) -> Result<String, Failed> {
        let mut args = vec![Arg::Ty(ty)];
        args.extend_from_slice(self.db.types.list(method.args));
        // Its own parameters are origins alone.
        let origins = self.db.param_shapes(method.def).len();
        args.extend(std::iter::repeat_n(Arg::Origin(self.db.types.erased), origins));
        let args = self.db.types.list_of(&args);
        let of = FnRef { def: method.def, args };
        if !traits::in_vtable(self.db, of) {
            return Ok("0".to_string());
        }
        match instance::resolve(self.db, of) {
            Target::Code(code) => Ok(format!("(P){}", self.value_of_code(code)?)),
            _ => Err(self.failed(format!("`{}` in a vtable", self.db.path(method.def)))),
        }
    }
}

/// `args` with their origins erased, as the arguments of an instance are.
fn known_args(db: &mut Db, args: List<Arg>) -> List<Arg> {
    let args: Vec<Arg> = db.types.list(args).to_vec();
    let args: Vec<Arg> = args.into_iter().map(|arg| instance::known_arg(db, arg)).collect();
    db.types.list_of(&args)
}
