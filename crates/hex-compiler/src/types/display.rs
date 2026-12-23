//! Types as they are written, for messages. An origin is shown where a
//! declaration writes one, and left out where it is not written.

use std::fmt::Write;

use hex_syntax::list::List;

use super::{
    ty::{Arg, Bounds, Field, FnMarks, Origin, OriginPart, TraitRef, TraitRefId, TyId, TyKind, ValueId, VarClass},
    values,
};
use crate::{
    db::Db,
    resolve::{Def, DefId},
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

    pub fn name_of(&self, def: DefId) -> String {
        self.def(def)
            .name
            .map_or("impl".to_string(), |name| self.text(name.name).to_string())
    }

    /// The path of `def`, from the name of its package.
    pub fn path(&self, def: DefId) -> String {
        let &Def { parent, .. } = self.def(def);
        match parent {
            Some(parent) => format!("{}::{}", self.path(parent), self.name_of(def)),
            None => self.name_of(def),
        }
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
                self.write_ty(out, to);
            }
            TyKind::Raw { mutable, to } => {
                out.push_str(if mutable { "*mut " } else { "*" });
                self.write_ty(out, to);
            }
            TyKind::Optional(of) => {
                out.push('?');
                self.write_ty(out, of);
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
            TyKind::Fn { marks, params, ret } => {
                self.write_marks(out, marks);
                out.push_str("fn(");
                self.write_all(out, self.types.list(params), |out, &ty| self.write_ty(out, ty));
                out.push_str("): ");
                self.write_ty(out, ret);
            }
            TyKind::Named { def, args } | TyKind::Call { def, args } => {
                out.push_str(&self.name_of(def));
                self.write_args(out, args);
            }
            TyKind::View { of, fields } => {
                self.write_ty(out, of);
                out.push_str("::{");
                self.write_all(out, self.types.list(fields), |out, &path| {
                    let names = self.types.list(path).iter().map(|&name| self.show_field(name));
                    out.push_str(&names.collect::<Vec<_>>().join("."));
                });
                out.push('}');
            }
            TyKind::Record { union, fields } => {
                out.push_str(if union { "union { " } else { "struct { " });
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
                let origin = self.show_origin(origin).filter(|origin| origin != "'static");
                out.push_str("any");
                if !traits.is_empty() || origin.is_some() {
                    self.write_bounds(out, traits, origin.into_iter().collect());
                }
            }
            TyKind::Type(bounds) => {
                out.push_str("type");
                if !bounds.traits.is_empty() {
                    self.write_bounds(out, bounds.traits, Vec::new());
                }
            }
            TyKind::Param(param) => out.push_str(&self.param_name(param)),
            TyKind::Assoc { of, item, args, .. } => {
                self.write_ty(out, of);
                out.push_str("::");
                out.push_str(&self.name_of(item));
                self.write_args(out, args);
            }
            TyKind::Opaque { def, .. } => {
                write_to(out, format_args!("some(...) from {}", self.name_of(def)));
            }
            TyKind::Closure { .. } => out.push_str("<closure>"),
            TyKind::Var { class, .. } => out.push_str(match class {
                VarClass::Any => "_",
                VarClass::Int => "<integer>",
                VarClass::Float => "<float>",
            }),
            TyKind::Error(_) => out.push_str("<error>"),
        }
    }

    fn write_marks(&self, out: &mut String, marks: FnMarks) {
        if marks.is_unsafe {
            out.push_str("unsafe ");
        }
        if marks.notrap {
            out.push_str("notrap ");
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
    fn write_args(&self, out: &mut String, args: List<Arg>) {
        let shown = |arg: &&Arg| match arg {
            Arg::Origin(origin) => self.show_origin(*origin).is_some(),
            _ => true,
        };
        let args: Vec<Arg> = self.types.list(args).iter().filter(shown).copied().collect();
        if args.is_empty() {
            return;
        }
        out.push('(');
        self.write_all(out, &args, |out, &arg| self.write_arg(out, arg));
        out.push(')');
    }

    fn write_trait(&self, out: &mut String, trait_ref: TraitRef) {
        if trait_ref.notrap {
            out.push_str("notrap ");
        }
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
        if bounds.linear {
            more.push("?Discard".to_string());
        }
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
                OriginPart::Erased | OriginPart::Fresh { .. } | OriginPart::Place { .. } => return None,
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
