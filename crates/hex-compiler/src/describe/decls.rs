//! What `@decls` lists: the items of a module, a type, or a trait (spec 7.8.10 to
//! 7.8.12).

use hex_syntax::{
    ast::{ItemKind, PatKind},
    list::List,
};

use super::{Of, Owner, Writer};
use crate::{
    bodies::tree::Node,
    db::Db,
    mir::instance::known,
    resolve::{DefId, DefKind},
    types::{
        impls,
        items::ConstKind,
        subst::Subst,
        traits,
        ty::{Arg, TraitRef, TyId, TyKind},
    },
};

/// Where an item is, for what its types name.
struct Inside {
    /// The arguments for what is around it.
    subst: Subst,
    /// It is an item of a trait, whose `Self` nothing tells.
    is_of_trait: bool,
}

impl Db {
    /// The trait of `ty`, a `type(...)` of it alone.
    pub(crate) fn only_trait(&self, ty: TyId) -> Option<TraitRef> {
        match self.types.kind(ty) {
            TyKind::Type(bounds) => match self.types.list(bounds.traits) {
                &[of] => Some(self.types.trait_ref(of)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The items of `owner`, whatever sees them, in the order of declaration. Those of a
    /// module's own files come after what is written in it.
    pub(crate) fn items_of(&mut self, owner: Owner) -> Vec<DefId> {
        match owner {
            Owner::Module(module) => {
                let items = self.package_items(self.def(module).package);
                let mut found = Vec::new();
                for &def in &items.defs {
                    if self.is_item_of(def, module) {
                        found.push(def);
                    }
                }
                found
            }
            Owner::Ty(ty) => match self.only_trait(ty) {
                Some(of) => self.members(of.def),
                None => {
                    let mut found = Vec::new();
                    for (impl_def, _) in self.inherent_of(ty) {
                        found.extend(self.members(impl_def));
                    }
                    found
                }
            },
        }
    }

    /// Whether a path from `module` may name `def`, one that no `use` brought there.
    fn is_item_of(&mut self, def: DefId, module: DefId) -> bool {
        let data = *self.def(def);
        // What an `extern` block declares is named like the items around it.
        let around = data.parent.map(|parent| *self.def(parent));
        let parent = match around {
            Some(around) if around.kind == DefKind::Foreign => around.parent,
            _ => data.parent,
        };
        let has_name = match data.kind {
            DefKind::Impl | DefKind::Foreign => false,
            DefKind::Const => !matches!(self.decl(def), Some((_, ItemKind::Comptime(_)))),
            // One of `core` is written `@name`.
            DefKind::Fn => !self.has_attr(def, "builtin"),
            _ => true,
        };
        (parent == Some(module)) && has_name
    }

    /// The impls of `ty` itself that apply to it, each with its arguments.
    fn inherent_of(&mut self, ty: TyId) -> Vec<(DefId, List<Arg>)> {
        let Some(head) = impls::head_of(&mut self.types, ty) else { return Vec::new() };
        let table = self.impl_table();
        let mut found = Vec::new();
        for &impl_def in table.inherent.get(&head).into_iter().flatten() {
            let Some((Some(args), _)) = impls::matched(self, None, impl_def, ty, List::EMPTY) else { continue };
            if traits::bounds_hold(self, None, impl_def, args) == Some(true) {
                found.push((impl_def, args));
            }
        }
        found
    }

    /// The arguments for the impl that `item`, one of the items of `ty`, is in.
    pub(crate) fn args_around(&mut self, item: DefId, ty: TyId) -> List<Arg> {
        let parent = self.impl_or_trait(item);
        let mut around = self.inherent_of(ty).into_iter();
        around
            .find(|&(own, _)| Some(own) == parent)
            .map_or(List::EMPTY, |(_, args)| args)
    }
}

impl Writer<'_> {
    /// What the module that sees them sees of the items of `owner`.
    pub fn decls(&mut self, owner: Owner) -> Node {
        let mut out = Vec::new();
        for item in self.db.items_of(owner) {
            if self.db.visible(self.db.def(item).vis, self.from) {
                out.push(self.decl(owner, item));
            }
        }
        self.slice(Of::Core("Decl"), out)
    }

    /// The `Decl` of `item`, an item of `owner`.
    pub fn decl(&mut self, owner: Owner, item: DefId) -> Node {
        let inside = self.inside(owner, item);
        let kind = self.kind_of(item, &inside);
        let owner = match owner {
            Owner::Module(module) => {
                let module = self.module(module);
                self.variant("Owner", "of_module", Some(module))
            }
            Owner::Ty(ty) => {
                let ty = self.ty(ty);
                self.variant("Owner", "of_type", Some(ty))
            }
        };
        let name = self.db.name_of(item);
        // Those of a type may depend on its parameters.
        let is_type = matches!(self.db.def(item).kind, DefKind::Struct | DefKind::Union);
        let is_open = is_type && !self.db.param_shapes(item).is_empty();
        let attributes = self.db.attributes(item);
        let own = if is_open { &[][..] } else { &attributes.own };
        let fields = [
            ("name", self.text(&name)),
            ("kind", kind),
            ("attrs", self.attrs(own, &Subst::default())),
            ("owner", owner),
            ("item", self.count(item.index())),
        ];
        self.structure("Decl", &fields)
    }

    fn inside(&mut self, owner: Owner, item: DefId) -> Inside {
        let Owner::Ty(ty) = owner else {
            return Inside { subst: Subst::default(), is_of_trait: false };
        };
        match self.db.only_trait(ty) {
            Some(of) => Inside {
                subst: Subst::of(of.def, of.args),
                is_of_trait: true,
            },
            None => {
                let args = self.db.args_around(item, ty);
                let subst = match self.db.impl_or_trait(item) {
                    Some(parent) => Subst::of(parent, args),
                    None => Subst::default(),
                };
                Inside { subst, is_of_trait: false }
            }
        }
    }

    fn module(&mut self, module: DefId) -> Node {
        self.number(module.index() as i128, TyKind::Module)
    }

    /// `ty`, which is written in an item, when it is known.
    fn known_ty(&mut self, ty: TyId, inside: &Inside) -> Option<TyId> {
        let ty = inside.subst.ty(self.db, None, ty);
        let ty = self.db.types.erase(ty);
        match self.db.types.has_params(Arg::Ty(ty)) {
            true => None,
            false => Some(known(self.db, ty)),
        }
    }

    fn optional_ty(&mut self, ty: Option<TyId>) -> Node {
        let ty = ty.map(|ty| self.ty(ty));
        let of = self.type_ty();
        self.optional(Of::Ty(of), ty)
    }

    fn kind_of(&mut self, item: DefId, inside: &Inside) -> Node {
        let has_params = !self.db.param_shapes(item).is_empty();
        let (name, payload) = match self.db.def(item).kind {
            DefKind::Fn => ("func", self.function_decl(item, inside)),
            DefKind::Module => ("module_decl", self.module(item)),
            DefKind::Trait => {
                let of = TraitRef {
                    def: item,
                    args: List::EMPTY,
                    fixed: List::EMPTY,
                    is_signature: false,
                };
                let ty = (!has_params).then(|| self.alone(of));
                ("trait_decl", self.optional_ty(ty))
            }
            DefKind::Struct | DefKind::Union | DefKind::ForeignType => {
                let own = TyKind::Named { def: item, args: List::EMPTY };
                let ty = (!has_params).then(|| self.intern(own));
                ("type_decl", self.optional_ty(ty))
            }
            kind => {
                let (name, ty) = match self.db.const_item(item).kind {
                    // An impl may give another than the trait does.
                    ConstKind::Type { value, .. } => ("type_decl", value.filter(|_| !inside.is_of_trait)),
                    ConstKind::Value { ty, .. } => ("constant", Some(ty)),
                    ConstKind::Inferred => ("constant", Some(self.db.body(item).ret)),
                    ConstKind::Failed(reported) => ("constant", Some(self.db.types.error(reported))),
                };
                let ty = ty.filter(|_| !has_params).and_then(|ty| self.known_ty(ty, inside));
                match (kind, ty) {
                    (DefKind::Static, Some(ty)) => ("static_decl", self.ty(ty)),
                    _ => (name, self.optional_ty(ty)),
                }
            }
        };
        self.variant("DeclKind", name, Some(payload))
    }

    /// The `FnDecl` of the function `item`.
    fn function_decl(&mut self, item: DefId, inside: &Inside) -> Node {
        let Some((parsed, ItemKind::Fn(decl))) = self.db.decl(item) else {
            unreachable!("a function is declared as one")
        };
        let signature = self.db.signature(item);
        let is_generic = inside.is_of_trait || !self.db.param_shapes(item).is_empty();
        let attributes = self.db.attributes(item);
        let mut run_time = signature.params.iter();
        let mut params = Vec::new();
        for (index, param) in parsed.ast.list(decl.params).iter().enumerate() {
            let name = match parsed.ast[param.pat].kind {
                PatKind::Bind { name, .. } => self.db.text(name.name).to_string(),
                _ => String::new(),
            };
            let is_comptime = param.is_comptime(&parsed.ast);
            let ty = if is_comptime { None } else { run_time.next().copied() };
            let ty = ty.filter(|_| !is_generic).and_then(|ty| self.known_ty(ty, inside));
            let fields = [
                ("name", self.text(&name)),
                ("is_comptime", self.flag(is_comptime)),
                ("ty", self.optional_ty(ty)),
                ("attrs", self.attrs(attributes.of_part(index), &Subst::default())),
            ];
            params.push(self.structure("Param", &fields));
        }
        let ret = match is_generic {
            true => None,
            false => self.known_ty(signature.ret, inside),
        };
        let fields = [
            ("generic", self.flag(is_generic)),
            ("params", self.slice(Of::Core("Param"), params)),
            ("ret", self.optional_ty(ret)),
            ("is_unsafe", self.flag(signature.marks.is_unsafe)),
        ];
        self.structure("FnDecl", &fields)
    }
}
