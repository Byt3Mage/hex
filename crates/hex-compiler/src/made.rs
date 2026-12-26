//! Declarations that the compiler makes for itself, which no file has. Each is
//! made of one that a file has, whose names and types its own text is read with.
//!
//! - A **value** is an expression in a body that is computed while the body is
//!   checked, as the condition of a `comptime if` is. It is a constant with the
//!   parameters of the declaration around it.
//! - An **instance** is a body with the arguments for its parameters put in,
//!   made when something in it is decided for each set of arguments (spec 7.2.5).
//!   It has no parameters left.
//!
//! What is asked of any other declaration is asked of these too, so the stages
//! after the checker know of neither.

use std::rc::Rc;

use hex_syntax::{ast::Ident, fx::HashMap, list::List, span::Span};

use crate::{
    bodies::tree::{Body, FnRef},
    db::Db,
    mir::instance::Code,
    resolve::{Def, DefId, DefKind},
    source::FileId,
    types::{
        carried,
        items::{ConstItem, ConstKind, Generics, Signature},
        subst::Subst,
        ty::{Arg, OriginPart},
    },
};

#[derive(Clone)]
pub enum Made {
    Value {
        of: DefId,
    },
    Instance {
        of: FnRef,
        /// The arguments of `of`, where each origin in a type is one of its own
        /// that nothing is known of (spec 10.15.2).
        given: Rc<Subst>,
    },
}

/// Every declaration that was made.
#[derive(Default)]
pub(crate) struct AllMade {
    by_def: HashMap<DefId, Made>,
    instances: HashMap<FnRef, DefId>,
    /// Where each thing that runs is first used.
    uses: HashMap<Code, (FileId, Span)>,
}

impl Db {
    pub(crate) fn made(&self, def: DefId) -> Option<&Made> {
        self.made.by_def.get(&def)
    }

    /// The declaration whose parameters are known in `def`.
    pub(crate) fn env_of(&self, def: DefId) -> DefId {
        let mut def = def;
        while let Some(&Made::Value { of }) = self.made(def) {
            def = of;
        }
        def
    }

    /// The arguments that stand in `def` for the parameters its text names.
    pub(crate) fn given(&self, def: DefId) -> Option<Rc<Subst>> {
        match self.made(self.env_of(def)) {
            Some(Made::Instance { given, .. }) => Some(given.clone()),
            _ => None,
        }
    }

    /// The function or constant that `def` is an instance of, or itself.
    pub(crate) fn declared_as(&self, def: DefId) -> FnRef {
        match self.made(def) {
            Some(&Made::Instance { of, .. }) => of,
            _ => FnRef { def, args: List::EMPTY },
        }
    }

    /// A constant for a value that is computed at `span` in the body of `of`. Its
    /// body is set by `set_value`.
    pub(crate) fn make_value(&mut self, of: DefId, span: Span) -> DefId {
        let around = *self.def(of);
        let name = around.name.map(|name| Ident { name: name.name, span });
        let def = self.add_def(Def {
            kind: DefKind::Const,
            name,
            item: None,
            parent: Some(of),
            ..around
        });
        self.made.by_def.insert(def, Made::Value { of });
        self.has_no_parameters(def, of);
        def
    }

    /// Gives the value `def` its body.
    pub(crate) fn set_value(&mut self, def: DefId, body: Body) {
        let kind = ConstKind::Value { ty: body.ret, value: None };
        self.const_items.set(def, ConstItem { kind, ..ConstItem::default() });
        self.bodies.set(def, body);
    }

    /// `def`, whose parameters are those of `like`, declares none itself.
    fn has_no_parameters(&mut self, def: DefId, like: DefId) {
        let resolution = self.resolution(like);
        self.set_resolution(def, resolution);
        self.shapes.set(def, Vec::new());
        self.generics.set(def, Generics::default());
    }

    /// What runs for `of`, whose arguments have no parameters: its instance when its
    /// body is checked for each set of arguments, and otherwise `of` itself.
    pub(crate) fn solid(&mut self, of: FnRef) -> FnRef {
        if self.body(of.def).varying.is_empty() {
            return of;
        }
        let def = match self.made.instances.get(&of) {
            Some(&def) => def,
            None => self.make_instance(of),
        };
        FnRef { def, args: List::EMPTY }
    }

    fn make_instance(&mut self, of: FnRef) -> DefId {
        let declared = *self.def(of.def);
        let opened = self.opened(of);
        let given = self.member_subst(of.def, opened);
        let def = self.add_def(Def { parent: Some(declared.module), ..declared });
        self.made.instances.insert(of, def);
        self.has_no_parameters(def, of.def);
        if declared.kind == DefKind::Fn {
            let own = self.signature(of.def);
            let params = own.params.iter().map(|&ty| given.ty(self, None, ty)).collect();
            let ret = given.ty(self, None, own.ret);
            let signature = Signature { params, ret, ..Signature::clone(&own) };
            self.signatures.set(def, signature);
        } else {
            let kind = match self.const_item(of.def).kind {
                ConstKind::Value { ty, value } => ConstKind::Value { ty: given.ty(self, None, ty), value },
                kind => kind,
            };
            self.const_items.set(def, ConstItem { kind, ..ConstItem::default() });
        }
        self.made
            .by_def
            .insert(def, Made::Instance { of, given: Rc::new(given) });
        self.report_instance(of, def);
        def
    }

    /// The arguments of `of`, in which each origin of a type is one that only this
    /// instance has, and the origins that are parameters stay themselves.
    fn opened(&mut self, of: FnRef) -> List<Arg> {
        let own = self.member_args(of.def);
        let mut next = 0;
        let mut args = self.types.list(of.args).to_vec();
        for (index, arg) in args.iter_mut().enumerate() {
            *arg = match *arg {
                Arg::Ty(ty) => Arg::Ty(carried::liven(self, ty, &mut |types| {
                    next += 1;
                    types.list_of(&[OriginPart::Hidden(next - 1)])
                })),
                Arg::Origin(_) => self.types.at(own, index),
                Arg::Value(_) => *arg,
            };
        }
        self.types.list_of(&args)
    }

    /// Keeps the errors in the body of the instance `def` of `of`, with a note where
    /// it is used. One that another instance has too is told once.
    fn report_instance(&mut self, of: FnRef, def: DefId) {
        let before = self.late_count();
        let mut found = self.body(def).diagnostics.clone();
        found.extend_from_slice(&self.mir(def).diagnostics);
        found.retain(|own| !self.is_late(own));
        for own in found {
            self.late_any(own);
        }
        // A value that is computed for it may have failed.
        let has_error = self.late_error_since(before);
        if let Some((file, span)) = self.used(Code::Fn(of)).filter(|_| has_error) {
            let what = format!(
                "this is for `{}`, which is used here",
                self.show_member(of.def, of.args)
            );
            self.note(file, span, what);
        }
    }

    /// Something at `place` uses `code`.
    pub(crate) fn use_at(&mut self, code: Code, place: (FileId, Span)) {
        self.made.uses.entry(code).or_insert(place);
    }

    /// Where `code` is first used.
    pub(crate) fn used(&self, code: Code) -> Option<(FileId, Span)> {
        self.made.uses.get(&code).copied()
    }
}
