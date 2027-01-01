//! Declarations that the compiler makes for itself, which no file has. Each is
//! made of one that a file has, whose names and types its own text is read with.
//!
//! - A **value** is an expression in a body that is computed while the body is
//!   checked, as the condition of a `comptime if` is. It is a constant with the
//!   parameters of the declaration around it.
//! - An **instance** is a body with the arguments for some of its parameters
//!   filled in: those that something in it depends on (spec 7.2.5). It is generic
//!   in the others, and what depends on those is decided in an instance of it.
//!
//! What is asked of any other declaration is asked of these too, so the stages
//! after the checker know of neither. Both take the same list of arguments as the
//! declaration that a file has. In the place of a parameter that is filled in, or
//! that a value does not depend on, there is `void` or 0, which nothing reads.

use std::rc::Rc;

use hex_syntax::{ast::Ident, fx::HashMap, list::List, span::Span};

use crate::{
    bodies::{
        self,
        tree::{Body, FnRef},
    },
    db::Db,
    describe::What,
    eval::DataId,
    mir::instance::Code,
    resolve::{Def, DefId, DefKind},
    source::FileId,
    types::{
        carried,
        items::{ConstItem, ConstKind, Generics, Signature},
        subst::Subst,
        ty::{Arg, OriginPart, TyId, TyKind},
        value::Value,
    },
};

#[derive(Clone)]
pub enum Made {
    Value { of: DefId },
    Instance(Rc<Instance>),
}

pub struct Instance {
    /// The body that this one is made of, and what is put in it. A parameter that
    /// is not filled in is its own argument.
    pub from: FnRef,
    /// The same, from the function or constant that no instance is before.
    pub of: FnRef,
    /// The parameters that it has itself, as `Db::member_args` gives them.
    own: List<Arg>,
    /// What is put in `from`, where each origin in a type is one that only this
    /// instance has and nothing is known of (spec 10.15.2).
    pub given: Rc<Subst>,
    /// The same, from the declaration that a file has.
    all: List<Arg>,
    pub all_given: Rc<Subst>,
    /// How many such origins there are.
    hidden: u32,
}

/// A value that is had already.
#[derive(Clone, Copy)]
pub(crate) enum Known {
    /// One that types can hold.
    Number(i128),
    Data(DataId),
}

/// Every declaration that was made.
#[derive(Default)]
pub(crate) struct AllMade {
    by_def: HashMap<DefId, Made>,
    instances: HashMap<FnRef, DefId>,
    /// Where each thing that runs is first used.
    uses: HashMap<Code, (FileId, Span)>,
    /// Each description, as each module sees it (`describe`).
    pub described: HashMap<(What, DefId), FnRef>,
    /// A constant for each value that is an argument (`Db::constant_of`).
    pub holding: HashMap<DataId, FnRef>,
    /// The constants that the type of a trait object fixes, by the trait's.
    pub fixed: HashMap<FnRef, FnRef>,
}

impl Db {
    pub(crate) fn made(&self, def: DefId) -> Option<&Made> {
        self.made.by_def.get(&def)
    }

    /// Whether `def` is a value that is computed while the body around it is checked.
    pub(crate) fn is_made_value(&self, def: DefId) -> bool {
        matches!(self.made(self.declared_as(def).def), Some(Made::Value { .. }))
    }

    /// The declaration whose parameters are known in `def`.
    pub(crate) fn env_of(&self, def: DefId) -> DefId {
        let mut def = def;
        while let Some(&Made::Value { of }) = self.made(def) {
            def = of;
        }
        def
    }

    /// The declaration that a file has which `def` is made of, or itself.
    pub(crate) fn written_as(&self, def: DefId) -> DefId {
        let mut def = def;
        loop {
            def = match self.made(def) {
                Some(&Made::Value { of }) => of,
                Some(Made::Instance(instance)) => instance.of.def,
                None => return def,
            };
        }
    }

    /// The arguments that stand in `def` for the parameters its text names.
    pub(crate) fn given(&self, def: DefId) -> Option<Rc<Subst>> {
        match self.made(self.env_of(def)) {
            Some(Made::Instance(instance)) => Some(instance.all_given.clone()),
            _ => None,
        }
    }

    /// The function or constant that `def` is an instance of, or itself.
    pub(crate) fn declared_as(&self, def: DefId) -> FnRef {
        match self.made(def) {
            Some(Made::Instance(instance)) => instance.of,
            _ => FnRef { def, args: List::EMPTY },
        }
    }

    /// The parameters that an instance has itself. `None` for what is not in one.
    pub(crate) fn instance_args(&self, def: DefId) -> Option<List<Arg>> {
        match self.made(self.env_of(def)) {
            Some(Made::Instance(instance)) => Some(instance.own),
            _ => None,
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

    /// A constant that holds `value`, which is of the type `ty`, for what is written at
    /// `span` in the body of `of`.
    pub(crate) fn make_known(&mut self, of: DefId, span: Span, ty: TyId, value: Known) -> FnRef {
        let def = self.make_value(of, span);
        let of = FnRef { def, args: List::EMPTY };
        let value = match value {
            Known::Number(value) => Some(self.types.intern_value(Value::constant(value))),
            Known::Data(id) => {
                self.set_value_of(Code::Fn(of), id);
                None
            }
        };
        let kind = ConstKind::Value { ty, value };
        self.const_items.set(def, ConstItem { kind, ..ConstItem::default() });
        let body = bodies::empty(self, def);
        self.bodies.set(def, body);
        of
    }

    /// `def`, whose parameters are those of `like`, declares none itself.
    fn has_no_parameters(&mut self, def: DefId, like: DefId) {
        let resolution = self.resolution(like);
        self.set_resolution(def, resolution);
        self.shapes.set(def, Vec::new());
        self.generics.set(def, Generics::default());
    }

    /// `of` with the arguments filled in that something in its body depends on, for
    /// as long as they are known: an instance when there is such a thing, and `of`
    /// itself otherwise. When the arguments have no parameters, this is what runs.
    pub(crate) fn solid(&mut self, of: FnRef) -> FnRef {
        let mut now = of;
        loop {
            let on = self.body(now.def).depends_on();
            let args = self.types.list(now.args);
            let is_open = |&index: &u32| self.types.has_params(args[index as usize]);
            if on.is_empty() || on.iter().any(is_open) {
                return now;
            }
            now = self.filled(now, &on, of);
        }
    }

    /// The instance of `of` with its arguments at `on` filled in, for `asked`.
    fn filled(&mut self, of: FnRef, on: &[u32], asked: FnRef) -> FnRef {
        let mut rest = self.types.list(of.args).to_vec();
        let own = self.member_args(of.def);
        let mut from = self.types.list(own).to_vec();
        for &index in on {
            let index = index as usize;
            from[index] = rest[index];
            rest[index] = self.unread(rest[index]);
        }
        let from = FnRef { def: of.def, args: self.types.list_of(&from) };
        let def = match self.made.instances.get(&from) {
            Some(&def) => def,
            None => self.make_instance(from, on, asked),
        };
        FnRef { def, args: self.types.list_of(&rest) }
    }

    /// What is in the place of `arg` where nothing reads it.
    pub(crate) fn unread(&mut self, arg: Arg) -> Arg {
        match arg {
            Arg::Ty(_) => Arg::Ty(self.types.intern(TyKind::Void)),
            Arg::Value(_) => Arg::Value(self.types.intern_value(Value::constant(0))),
            Arg::Origin(_) => arg,
        }
    }

    fn make_instance(&mut self, from: FnRef, on: &[u32], asked: FnRef) -> DefId {
        let declared = *self.def(from.def);
        let around = match self.made(from.def) {
            Some(Made::Instance(instance)) => Some(instance.clone()),
            _ => None,
        };
        let mut own = self.member_args(from.def);
        let (of, all, mut hidden) = match around {
            Some(around) => (around.of, around.all, around.hidden),
            None => (FnRef { def: from.def, args: own }, own, 0),
        };
        let mut opened = self.types.list(from.args).to_vec();
        let mut left = self.types.list(own).to_vec();
        for &index in on {
            let index = index as usize;
            left[index] = self.unread(left[index]);
            if let Arg::Ty(ty) = opened[index] {
                // Each origin of a type is one that only this instance has.
                opened[index] = Arg::Ty(carried::liven(self, ty, &mut |types| {
                    hidden += 1;
                    types.list_of(&[OriginPart::Hidden(hidden - 1)])
                }));
            }
        }
        own = self.types.list_of(&left);
        let opened = self.types.list_of(&opened);
        let given = self.member_subst(from.def, opened);
        let plain = self.member_subst(from.def, from.args);
        let all = self.put_in(&given, all);
        let instance = Instance {
            from,
            of: FnRef { args: self.put_in(&plain, of.args), ..of },
            own,
            all,
            all_given: Rc::new(self.member_subst(from.def, all)),
            given: Rc::new(given),
            hidden,
        };
        let given = instance.given.clone();
        let def = self.add_def(Def { parent: Some(declared.module), ..declared });
        self.made.instances.insert(from, def);
        self.made.by_def.insert(def, Made::Instance(Rc::new(instance)));
        self.has_no_parameters(def, from.def);
        if declared.kind == DefKind::Fn {
            let own = self.signature(from.def);
            let params = own.params.iter().map(|&ty| given.ty(self, None, ty)).collect();
            let ret = given.ty(self, None, own.ret);
            let signature = Signature { params, ret, ..Signature::clone(&own) };
            self.signatures.set(def, signature);
        } else {
            let kind = match self.const_item(from.def).kind {
                ConstKind::Value { ty, value } => ConstKind::Value { ty: given.ty(self, None, ty), value },
                kind => kind,
            };
            self.const_items.set(def, ConstItem { kind, ..ConstItem::default() });
        }
        self.report_instance(asked, def);
        def
    }

    pub(crate) fn put_in(&mut self, subst: &Subst, args: List<Arg>) -> List<Arg> {
        let args = self.types.list(args).to_vec();
        let args: Vec<Arg> = args.into_iter().map(|arg| subst.arg(self, None, arg)).collect();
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
        if !self.late_error_since(before) {
            return;
        }
        let what = format!("this is for `{}`", self.show_member(of.def, of.args));
        match self.used(Code::Fn(of)) {
            Some((file, span)) => {
                self.note(file, span, format!("{what}, which is used here"));
                self.note_value(file);
            }
            // The type behind the `some(...)` of its result is asked for before it is called.
            None => {
                let span = self.def_span(of.def);
                self.note(self.def(of.def).file, span, what);
            }
        }
    }

    /// When all that was shown so far is in `file`, of another package than the value that is being
    /// computed: says which one that is. It is the program's own part in the error of a library.
    pub(crate) fn note_value(&mut self, file: FileId) {
        let Some(def) = self.eval_root().and_then(|code| self.def_of(code)) else { return };
        let def = self.written_as(def);
        let own = *self.def(def);
        if !self.package_items(own.package).files.contains(&file) {
            let (span, name) = (self.def_span(def), self.canonical_path(def));
            self.note(own.file, span, format!("this is for the value of `{name}`"));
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
