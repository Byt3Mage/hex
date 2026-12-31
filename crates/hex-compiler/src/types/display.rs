//! Types as they are written, for messages. An origin is shown where a
//! declaration writes one, and left out where it is not written.

use std::fmt::Write;

use hex_syntax::list::List;

use super::{
    items::ParamKind,
    sets,
    ty::{Arg, Bounds, Field, FnMarks, Origin, OriginPart, TraitRef, TraitRefId, TyId, TyKind, ValueId, VarClass},
    value::Call,
    values,
};
use crate::{
    db::Db,
    resolve::{Def, DefId, DefKind},
};

/// Where a message stops writing a type out.
const LONGEST: usize = 240;

impl Db {
    pub fn show(&self, ty: TyId) -> String {
        let mut out = String::new();
        self.write_ty(&mut out, ty);
        out
    }

    pub fn show_value(&self, value: ValueId) -> String {
        values::show(self, self.types.value(value))
    }

    pub fn show_trait(&self, trait_ref: TraitRef) -> String {
        let mut out = String::new();
        self.write_trait(&mut out, trait_ref);
        out
    }

    pub fn show_field(&self, field: Field) -> String {
        match field {
            Field::Named(name) => self.text(name).to_string(),
            Field::Index(index) => index.to_string(),
        }
    }

    /// The name of the field or variant `index` of `ty`; its index when it has
    /// none, as a capture of a closure.
    pub fn show_part(&self, ty: TyId, index: u32) -> String {
        let at = index as usize;
        let name = match self.types.kind(ty) {
            TyKind::Named { def, .. } => {
                let fields = self.fields.done(def);
                fields.and_then(|fields| fields.fields.get(at)).map(|field| field.name)
            }
            TyKind::Record { fields, .. } => self.types.list(fields).get(at).map(|&(name, _)| name),
            _ => None,
        };
        self.show_field(name.unwrap_or(Field::Index(index)))
    }

    pub fn name_of(&self, def: DefId) -> String {
        self.def(def)
            .name
            .map_or("impl".to_string(), |name| self.text(name.name).to_string())
    }

    /// The path of `def`, from the name of its package.
    pub fn path(&self, def: DefId) -> String {
        let def = self.env_of(def);
        let &Def { parent, .. } = self.def(def);
        match parent {
            Some(parent) => format!("{}::{}", self.path(parent), self.name_of(def)),
            None => self.name_of(def),
        }
    }

    /// `call` as it is written, or nearly so.
    pub fn show_call(&self, call: Call) -> String {
        let args = self.types.list(call.args);
        if self.made(call.def).is_some() {
            // What a `comptime` declaration gives has its name.
            return self.name_of(call.def);
        }
        if self.def(call.def).kind != DefKind::Fn {
            let own = match args.first() {
                Some(&Arg::Ty(ty)) => self.show(ty),
                _ => String::new(),
            };
            return format!("{own}::{}", self.name_of(call.def));
        }
        let mut out = match self.builtins.iter().find(|&(_, &own)| own == call.def) {
            Some((&name, _)) => format!("@{}(", self.text(name)),
            None => format!("{}(", self.name_of(call.def)),
        };
        let is_bool = |index: usize| {
            let generics = self.generics.done(call.def)?;
            let ty = match generics.params.get(index) {
                Some(param) => match param.kind {
                    ParamKind::Value(ty) => ty,
                    _ => return None,
                },
                None => *self
                    .signatures
                    .done(call.def)?
                    .params
                    .get(index - generics.params.len())?,
            };
            Some(self.types.kind(ty) == TyKind::Bool)
        };
        let shown = |&(_, arg): &(usize, Arg)| match arg {
            Arg::Origin(origin) => self.show_origin(origin).is_some(),
            _ => true,
        };
        let args: Vec<(usize, Arg)> = args.iter().copied().enumerate().filter(shown).collect();
        self.write_all(&mut out, &args, |out, &(index, arg)| match arg {
            Arg::Value(value) if is_bool(index) == Some(true) => match self.types.value(value).as_constant() {
                Some(value) => out.push_str(if value == 0 { "false" } else { "true" }),
                None => self.write_arg(out, arg),
            },
            _ => self.write_arg(out, arg),
        });
        out.push(')');
        out
    }

    /// The function or constant `def` with `args`, in the order of
    /// `member_args`: `demo::max(i32)`, `<String as Eq>::eq`, or
    /// `<impl List(T)>::push(i32)`.
    pub fn show_member(&self, def: DefId, args: List<Arg>) -> String {
        let mut out = String::new();
        let args = self.types.list(args);
        let Some(parent) = self.impl_or_trait(def) else {
            out.push_str(&self.path(def));
            self.write_args(&mut out, args);
            return out;
        };
        let mut own = args;
        out.push('<');
        if let (DefKind::Trait, Some((&of, rest))) = (self.def(parent).kind, args.split_first()) {
            let count = self.generics.done(parent).map_or(0, |generics| generics.params.len());
            let (of_trait, rest) = rest.split_at(count.min(rest.len()));
            own = rest;
            self.write_arg(&mut out, of);
            write_to(&mut out, format_args!(" as {}", self.name_of(parent)));
            self.write_args(&mut out, of_trait);
        } else if let Some(header) = self.impl_headers.done(parent) {
            out.push_str("impl ");
            if let Some(trait_ref) = header.trait_ref {
                self.write_trait(&mut out, trait_ref);
                out.push_str(" for ");
            }
            self.write_ty(&mut out, header.self_ty);
        }
        write_to(&mut out, format_args!(">::{}", self.name_of(def)));
        self.write_args(&mut out, own);
        out
    }

    fn write_ty(&self, out: &mut String, ty: TyId) {
        if out.len() > LONGEST {
            if !out.ends_with('…') {
                out.push('…');
            }
            return;
        }
        let kind = self.types.kind(ty);
        match kind {
            TyKind::Bool => out.push_str("bool"),
            TyKind::Char => out.push_str("char"),
            TyKind::Void => out.push_str("void"),
            TyKind::Never => out.push_str("never"),
            TyKind::Str => out.push_str("str"),
            TyKind::Module => out.push_str("module"),
            TyKind::Int { signed, bits } => write_to(out, format_args!("{}{bits}", if signed { 'i' } else { 'u' })),
            TyKind::Size { signed } => out.push_str(if signed { "isize" } else { "usize" }),
            TyKind::Float { bits } => write_to(out, format_args!("f{bits}")),
            TyKind::Ref { mutable, origin, to } => {
                out.push('&');
                if mutable {
                    out.push_str("mut ");
                }
                if let Some(origin) = self.show_origin(origin) {
                    out.push_str(&origin);
                    out.push(' ');
                }
                self.write_pointee(out, to);
            }
            TyKind::Raw { mutable, to } => {
                out.push_str(if mutable { "*mut " } else { "*" });
                self.write_pointee(out, to);
            }
            TyKind::Own(to) => {
                out.push_str("*own ");
                self.write_pointee(out, to);
            }
            TyKind::Slice(of) => {
                out.push('[');
                self.write_ty(out, of);
                out.push(']');
            }
            TyKind::Array(elem, len) => {
                out.push('[');
                self.write_ty(out, elem);
                out.push_str("; ");
                self.write_arg(out, Arg::Value(len));
                out.push(']');
            }
            TyKind::Simd(elem, lanes) => {
                out.push_str("simd(");
                self.write_ty(out, elem);
                out.push_str(", ");
                self.write_arg(out, Arg::Value(lanes));
                out.push(')');
            }
            TyKind::Pattern { base, set } => {
                self.write_ty(out, base);
                out.push_str(" is ");
                out.push_str(&sets::show(self, base, set));
            }
            TyKind::Fn { marks, params, ret } => {
                self.write_marks(out, marks);
                out.push_str("fn(");
                self.write_all(out, self.types.list(params), |out, &ty| self.write_ty(out, ty));
                out.push_str("): ");
                self.write_ty(out, ret);
            }
            TyKind::Call { def, args } => out.push_str(&self.show_call(Call { def, args })),
            TyKind::Named { def, args } => match (self.core_name(def), self.types.list(args)) {
                (Some("Option"), &[Arg::Ty(some)]) => {
                    out.push('?');
                    self.write_operand(out, some);
                }
                (Some("Result"), &[Arg::Ty(ok), Arg::Ty(err)]) => {
                    self.write_operand(out, ok);
                    out.push('!');
                    self.write_operand(out, err);
                }
                _ => {
                    out.push_str(&self.name_of(def));
                    self.write_args(out, self.types.list(args));
                }
            },
            TyKind::Record { union, fields } => {
                let word = if union { "union" } else { "struct" };
                if fields.is_empty() {
                    out.push_str(word);
                    out.push_str(" {}");
                    return;
                }
                out.push_str(word);
                out.push_str(" { ");
                self.write_all(out, self.types.list(fields), |out, &(name, ty)| {
                    if let Field::Named(name) = name {
                        out.push_str(self.text(name));
                        if union && (self.types.kind(ty) == TyKind::Void) {
                            return;
                        }
                        out.push_str(": ");
                    }
                    self.write_ty(out, ty);
                });
                out.push_str(" }");
            }
            TyKind::Any { traits, origin } => {
                let origin = self.show_origin(origin);
                out.push_str("any");
                if !traits.is_empty() || origin.is_some() {
                    self.write_bounds(out, traits, origin.into_iter().collect());
                }
            }
            TyKind::Type(bounds) => out.push_str(&self.show_bounds(bounds)),
            TyKind::Param(param) => out.push_str(&self.param_name(param)),
            TyKind::Assoc { of, item, args, .. } => {
                self.write_ty(out, of);
                out.push_str("::");
                out.push_str(&self.name_of(item));
                self.write_args(out, self.types.list(args));
            }
            TyKind::Opaque { def, .. } => {
                write_to(out, format_args!("some(...) from {}", self.name_of(def)));
            }
            TyKind::Closure { .. } => out.push_str("<closure>"),
            TyKind::FnDef { def, args } => {
                out.push_str("fn ");
                out.push_str(&self.name_of(def));
                self.write_args(out, self.types.list(args));
            }
            TyKind::Carried(_) => {}
            TyKind::Var { class, .. } => out.push_str(match class {
                VarClass::Any => "_",
                VarClass::Int => "<integer>",
                VarClass::Float => "<float>",
            }),
            TyKind::Error(_) => out.push_str("<error>"),
        }
    }

    /// `ty` beside a `?` or a `!`, in parentheses when the mark would be read as
    /// part of it.
    fn write_operand(&self, out: &mut String, ty: TyId) {
        let joins = matches!(self.types.kind(ty), TyKind::Fn { .. } | TyKind::Pattern { .. });
        self.write_grouped(out, ty, joins || self.is_result(ty));
    }

    /// What a pointer is to, in parentheses when it is a `T!E` or a pattern type, whose `!`
    /// or `is` would take the pointer as its `T`.
    fn write_pointee(&self, out: &mut String, ty: TyId) {
        let joins = matches!(self.types.kind(ty), TyKind::Pattern { .. });
        self.write_grouped(out, ty, joins || self.is_result(ty));
    }

    fn is_result(&self, ty: TyId) -> bool {
        matches!(self.types.kind(ty), TyKind::Named { def, .. } if self.core_name(def) == Some("Result"))
    }

    fn write_grouped(&self, out: &mut String, ty: TyId, grouped: bool) {
        if grouped {
            out.push('(');
        }
        self.write_ty(out, ty);
        if grouped {
            out.push(')');
        }
    }

    fn write_marks(&self, out: &mut String, marks: FnMarks) {
        if marks.is_unsafe {
            out.push_str("unsafe ");
        }
        if let Some(abi) = marks.abi {
            write_to(out, format_args!("extern \"{}\" ", self.text(abi)));
        }
    }

    fn write_all<T>(&self, out: &mut String, parts: &[T], mut write: impl FnMut(&mut String, &T)) {
        for (index, part) in parts.iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            write(out, part);
        }
    }

    fn write_arg(&self, out: &mut String, arg: Arg) {
        match arg {
            Arg::Ty(ty) => self.write_ty(out, ty),
            Arg::Value(value) => out.push_str(&values::show(self, self.types.value(value))),
            Arg::Origin(origin) => out.push_str(&self.show_origin(origin).unwrap_or_default()),
        }
    }

    /// `(args)`, without the origins that are not written. Nothing for none.
    fn write_args(&self, out: &mut String, args: &[Arg]) {
        let shown = |arg: &&Arg| match arg {
            Arg::Origin(origin) => self.show_origin(*origin).is_some(),
            _ => true,
        };
        let args: Vec<Arg> = args.iter().filter(shown).copied().collect();
        if args.is_empty() {
            return;
        }
        out.push('(');
        self.write_all(out, &args, |out, &arg| self.write_arg(out, arg));
        out.push(')');
    }

    fn write_trait(&self, out: &mut String, trait_ref: TraitRef) {
        out.push_str(&self.name_of(trait_ref.def));
        let mut parts: Vec<String> = Vec::new();
        for &arg in self.types.list(trait_ref.args) {
            let mut part = String::new();
            self.write_arg(&mut part, arg);
            if !part.is_empty() {
                parts.push(part);
            }
        }
        for &(item, arg) in self.types.list(trait_ref.fixed) {
            let mut part = format!("{} = ", self.name_of(item));
            self.write_arg(&mut part, arg);
            parts.push(part);
        }
        if !parts.is_empty() {
            write_to(out, format_args!("({})", parts.join(", ")));
        }
    }

    fn write_bounds(&self, out: &mut String, traits: List<TraitRefId>, more: Vec<String>) {
        let mut parts: Vec<String> = Vec::new();
        for &id in self.types.list(traits) {
            parts.push(self.show_trait(self.types.trait_ref(id)));
        }
        parts.extend(more);
        write_to(out, format_args!("({})", parts.join(", ")));
    }

    /// `type(...)` as a declaration writes it.
    pub fn show_bounds(&self, bounds: Bounds) -> String {
        let mut more = Vec::new();
        if !bounds.outlives.is_empty() {
            more.extend(self.show_origin(bounds.outlives));
        }
        let mut out = "type".to_string();
        if !bounds.traits.is_empty() || !more.is_empty() {
            self.write_bounds(&mut out, bounds.traits, more);
        }
        out
    }

    /// An origin as it can be written. `None` for one that is not known, or
    /// was not written.
    fn show_origin(&self, origin: Origin) -> Option<String> {
        let mut parts = Vec::new();
        for &part in self.types.list(origin) {
            parts.push(match part {
                OriginPart::Static => "'static".to_string(),
                OriginPart::Generic(param) => self.param_name(param),
                OriginPart::Erased
                | OriginPart::Fresh { .. }
                | OriginPart::Place { .. }
                | OriginPart::Hidden(_)
                | OriginPart::Region(_)
                | OriginPart::Given { .. } => {
                    return None;
                }
            });
        }
        match &parts[..] {
            [one] => Some(one.clone()),
            _ => Some(format!("{{{}}}", parts.join(", "))),
        }
    }
}

fn write_to(out: &mut String, args: std::fmt::Arguments) {
    // Writing to a string cannot fail.
    let _ = out.write_fmt(args);
}
