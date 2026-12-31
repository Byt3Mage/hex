//! The canonical name of a type, and its type id (spec 12.3).

use std::fmt::Write;

use hex_syntax::list::List;

use super::{
    TypeErrorKind, sets,
    ty::{Arg, Field, OriginPart, TraitRefId, TyId, TyKind},
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
};

impl Db {
    /// The id of `ty`, which has no parameters: a hash of its canonical name.
    /// Two types with one id are an error, so an id is never of another type.
    pub fn type_id(&mut self, ty: TyId) -> u64 {
        let ty = self.types.erase(ty);
        let name = self.canonical_name(ty);
        // FNV-1a, which any build and any tool can repeat.
        let mut hash = 0xcbf2_9ce4_8422_2325_u64;
        for byte in name.bytes() {
            hash = (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3);
        }
        let first = *self.type_ids.entry(hash).or_insert(ty);
        if (first != ty) && (self.canonical_name(first) != name) {
            let other = self.canonical_name(first);
            self.late_error(None, TypeErrorKind::SameId { ty: name, other });
        }
        hash
    }

    /// The text that names `ty` alone, in every build of the program.
    pub fn canonical_name(&self, ty: TyId) -> String {
        let mut out = String::new();
        self.write_canonical(&mut out, ty, None);
        out
    }

    /// `param` is the position of the parameter that `ty` is in, whose own
    /// origins are not written.
    fn write_canonical(&self, out: &mut String, ty: TyId, param: Option<u32>) {
        match self.types.kind(ty) {
            TyKind::Ref { mutable, origin, to } => {
                out.push('&');
                if mutable {
                    out.push_str("mut ");
                }
                for &part in self.types.list(origin) {
                    // It names a parameter of the function type around it.
                    let (named, path) = match part {
                        OriginPart::Fresh { param, .. } => (param, List::EMPTY),
                        OriginPart::Place { param, path, .. } => (param, path),
                        OriginPart::Erased
                        | OriginPart::Static
                        | OriginPart::Generic(_)
                        | OriginPart::Hidden(_)
                        | OriginPart::Region(_)
                        | OriginPart::Given { .. } => {
                            continue;
                        }
                    };
                    if (param != Some(named)) || !path.is_empty() {
                        let _ = write!(out, "'{named}");
                        for &field in self.types.list(path) {
                            let _ = write!(out, ".{}", self.show_field(field));
                        }
                        out.push(' ');
                    }
                }
                self.write_canonical(out, to, param);
            }
            TyKind::Raw { mutable, to } => {
                out.push_str(if mutable { "*mut " } else { "*" });
                self.write_canonical(out, to, param);
            }
            TyKind::Own(to) => {
                out.push_str("*own ");
                self.write_canonical(out, to, param);
            }
            TyKind::Slice(elem) => {
                out.push('[');
                self.write_canonical(out, elem, param);
                out.push(']');
            }
            TyKind::Array(elem, len) => {
                out.push('[');
                self.write_canonical(out, elem, param);
                let _ = write!(out, "; {}]", self.show_value(len));
            }
            TyKind::Simd(elem, lanes) => {
                out.push_str("simd(");
                self.write_canonical(out, elem, param);
                let _ = write!(out, ", {})", self.show_value(lanes));
            }
            TyKind::Pattern { base, set } => {
                out.push('(');
                self.write_canonical(out, base, param);
                let _ = write!(out, " is {})", sets::show(self, base, set));
            }
            TyKind::Fn { marks, params, ret } => {
                if marks.is_unsafe {
                    out.push_str("unsafe ");
                }
                if let Some(abi) = marks.abi {
                    let _ = write!(out, "extern \"{}\" ", self.text(abi));
                }
                out.push_str("fn");
                self.write_signature(out, params, ret);
            }
            TyKind::Named { def, args } | TyKind::Call { def, args } => {
                out.push_str(&self.canonical_path(def));
                self.write_canonical_args(out, args, param);
            }
            TyKind::Record { union, fields } => {
                out.push_str(if union { "union { " } else { "struct { " });
                for (index, &(name, ty)) in self.types.list(fields).iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    if let Field::Named(name) = name {
                        let _ = write!(out, "{}: ", self.text(name));
                    }
                    self.write_canonical(out, ty, param);
                }
                out.push_str(" }");
            }
            TyKind::Any { traits, .. } => {
                out.push_str("any(");
                self.write_canonical_traits(out, traits, param);
                out.push(')');
            }
            TyKind::Closure { id, args } => {
                let closure = &self.closures[id.0 as usize];
                let same_body = self.closures[..id.0 as usize].iter().rev();
                let index = same_body.take_while(|other| other.def == closure.def).count();
                let around = self.declared_as(closure.def);
                let _ = write!(out, "closure#{index} in {}", self.canonical_path(around.def));
                // An instance has the arguments that are filled in, and the type has
                // the others.
                let filled = self.types.list(around.args).iter();
                let filled = filled.map(|&arg| Some(arg).filter(|&arg| !self.types.has_params(arg)));
                let filled = filled.chain(std::iter::repeat(None));
                let args = self.types.list(args).iter().zip(filled);
                let args = args.map(|(&own, filled)| filled.unwrap_or(own));
                self.write_canonical_each(out, args, param);
                self.write_signature(out, closure.params, closure.ret);
            }
            TyKind::FnDef { def, args } => {
                let _ = write!(out, "fn {}", self.canonical_path(def));
                self.write_canonical_args(out, args, param);
            }
            // Each is written in one way.
            _ => out.push_str(&self.show(ty)),
        }
    }

    /// The path of `def`. An item of the prelude is its name alone.
    pub(crate) fn canonical_path(&self, def: DefId) -> String {
        match self.impl_or_trait(def) {
            _ if self.is_prelude(def) => self.name_of(def),
            // Impls have no names, and their place in the program is their own.
            Some(parent) if self.def(parent).kind == DefKind::Impl => {
                let header = self.impl_headers.done(parent);
                let own = header.map_or(String::new(), |header| self.canonical_name(header.self_ty));
                format!("<{own}>::{}", self.name_of(def))
            }
            _ => self.path(def),
        }
    }

    fn write_signature(&self, out: &mut String, params: List<TyId>, ret: TyId) {
        out.push('(');
        for (index, &param) in self.types.list(params).iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            self.write_canonical(out, param, Some(index as u32));
        }
        out.push_str("): ");
        self.write_canonical(out, ret, None);
    }

    fn write_canonical_args(&self, out: &mut String, args: List<Arg>, param: Option<u32>) {
        self.write_canonical_each(out, self.types.list(args).iter().copied(), param);
    }

    fn write_canonical_each(&self, out: &mut String, args: impl Iterator<Item = Arg>, param: Option<u32>) {
        let mut before = "(";
        for arg in args {
            if let Arg::Origin(_) = arg {
                continue;
            }
            out.push_str(before);
            before = ", ";
            match arg {
                Arg::Ty(ty) => self.write_canonical(out, ty, param),
                Arg::Value(value) => out.push_str(&self.show_value(value)),
                Arg::Origin(_) => {}
            }
        }
        if before == ", " {
            out.push(')');
        }
    }

    fn write_canonical_traits(&self, out: &mut String, traits: List<TraitRefId>, param: Option<u32>) {
        for (index, &id) in self.types.list(traits).iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            let of = self.types.trait_ref(id);
            out.push_str(&self.canonical_path(of.def));
            self.write_canonical_args(out, of.args, param);
            for &(item, arg) in self.types.list(of.fixed) {
                let _ = write!(out, " {} = ", self.name_of(item));
                match arg {
                    Arg::Ty(ty) => self.write_canonical(out, ty, param),
                    Arg::Value(value) => out.push_str(&self.show_value(value)),
                    Arg::Origin(_) => {}
                }
            }
        }
    }
}
