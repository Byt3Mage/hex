//! The descriptions of types that `@typeinfo` gives, and those of declarations that
//! `@decls` lists (spec 7.8).
//!
//! A description is a constant that the compiler writes, as a program could if the
//! fields of `core::reflect` were all `pub`: its typed tree is made here, and then
//! computed as that of any constant is. The shape of the types is declared in
//! `core/reflect.hxl` alone, and each of their fields and variants is found by its
//! name.

mod decls;

use std::rc::Rc;

use hex_syntax::{fx::HashSet, list::List, span::Span};

use crate::{
    attributes::Attributes,
    bodies::{
        self, BodyErrorKind,
        tree::{Body, Coercion, Expr, FnRef, Kind, Node},
    },
    db::Db,
    diagnostics::Diagnostic,
    mir::{
        glue,
        instance::{Code, known},
    },
    resolve::{DefId, DefKind},
    types::{
        closures, kinds,
        lower::origins_in,
        sets,
        subst::Subst,
        traits,
        ty::{Arg, Bounds, Field, OriginPart, TraitRef, TraitRefId, TyId, TyKind},
        value::Value,
    },
};

/// The type of a part, by its name in the module of the description when it has one there.
#[derive(Clone, Copy)]
pub(crate) enum Of {
    Core(&'static str),
    Ty(TyId),
}

/// What a description is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum What {
    /// A `TypeInfo`
    Type(TyId),
    /// A `&'static [Decl]`
    Decls(Owner),
    /// The `Decl` of one item
    Decl(Owner, DefId),
    /// The `Item` of the declaration that macros are given under this number
    Item(u32),
}

impl What {
    /// The module of `core` that declares the types of the description, and the name of its
    /// own.
    fn declared(self) -> [&'static str; 2] {
        match self {
            What::Item(_) => ["macros", "Item"],
            _ => ["reflect", "TypeInfo"],
        }
    }
}

/// What declares the items that `@decls` lists.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Owner {
    Module(DefId),
    /// A declared type, or a `type(...)` of one trait. It has no parameters.
    Ty(TyId),
}

pub(crate) struct Writer<'a> {
    pub db: &'a mut Db,
    what: What,
    /// The module of `core` that declares the types of the parts.
    module: &'static str,
    /// The module that sees the type.
    from: DefId,
    body: Body,
    span: Span,
}

impl Db {
    /// The constant that describes `what`, whose types have no parameters, with what the
    /// module `from` sees of it.
    pub(crate) fn described(&mut self, what: What, from: DefId) -> FnRef {
        let sees_all = match what {
            What::Type(ty) => !matches!(
                self.types.kind(ty),
                TyKind::Named { .. } | TyKind::Any { .. } | TyKind::Type(_) | TyKind::Opaque { .. }
            ),
            What::Decls(_) => false,
            What::Decl(..) | What::Item(_) => true,
        };
        let from = if sees_all { self.package_items(Self::CORE).root } else { from };
        if let Some(&known) = self.made.described.get(&(what, from)) {
            return known;
        }
        let declared = what.declared();
        let around = self.core_path(&declared).unwrap_or(from);
        let span = self.def_span(around);
        let def = self.make_value(around, span);
        let body = bodies::empty(self, def);
        let mut writer = Writer {
            db: self,
            what,
            module: declared[0],
            from,
            body,
            span,
        };
        let root = match what {
            What::Type(ty) => writer.info(ty),
            What::Decls(owner) => writer.decls(owner),
            What::Decl(owner, item) => writer.decl(owner, item),
            What::Item(given) => writer.item(given),
        };
        let mut body = writer.body;
        body.root = Some(root);
        body.ret = body[root].ty;
        body.result = body.ret;
        self.set_value(def, body);
        let of = FnRef { def, args: List::EMPTY };
        self.made.described.insert((what, from), of);
        of
    }
}

impl Writer<'_> {
    // ---------------------------------------------------------------------
    // The parts of the tree

    fn node(&mut self, kind: Kind, ty: TyId) -> Node {
        self.body.exprs.push(Expr { kind, ty, span: self.span });
        Node(self.body.exprs.len() as u32 - 1)
    }

    fn intern(&mut self, kind: TyKind) -> TyId {
        self.db.types.intern(kind)
    }

    /// Something that `core` lacks.
    fn missing(&mut self, name: String) -> Node {
        let file = self.db.def(self.body.def).file;
        let error = Diagnostic::body(file, self.span, BodyErrorKind::MissingCore { name });
        self.body.diagnostics.push(error);
        let void = self.intern(TyKind::Void);
        self.node(Kind::Error, void)
    }

    fn ty_of(&mut self, of: Of) -> TyId {
        match of {
            Of::Ty(ty) => ty,
            Of::Core(name) => match self.db.core_path(&[self.module, name]) {
                Some(def) => self.intern(TyKind::Named { def, args: List::EMPTY }),
                None => self.intern(TyKind::Void),
            },
        }
    }

    /// The index of the field or variant `name` of the type `of`.
    fn index(&mut self, of: &'static str, name: &str) -> Option<u32> {
        let def = self.db.core_path(&[self.module, of])?;
        let name = Field::Named(self.db.interner.intern(name));
        let fields = self.db.fields(def);
        let index = fields.fields.iter().position(|field| field.name == name)?;
        Some(index as u32)
    }

    pub fn structure(&mut self, of: &'static str, fields: &[(&str, Node)]) -> Node {
        let ty = self.ty_of(Of::Core(of));
        let mut parts = Vec::with_capacity(fields.len());
        for &(name, value) in fields {
            match self.index(of, name) {
                Some(index) => parts.push((index, value)),
                None => return self.missing(format!("{}::{of}::{name}", self.module)),
            }
        }
        self.node(Kind::Struct(parts), ty)
    }

    pub fn variant(&mut self, of: &'static str, name: &str, payload: Option<Node>) -> Node {
        let ty = self.ty_of(Of::Core(of));
        match self.index(of, name) {
            Some(variant) => self.node(Kind::Union { variant, payload }, ty),
            None => self.missing(format!("{}::{of}::{name}", self.module)),
        }
    }

    /// The variant of `TypeInfo` that a type is.
    fn of_kind(&mut self, name: &str, payload: Node) -> Node {
        self.variant("TypeInfo", name, Some(payload))
    }

    pub fn text(&mut self, text: &str) -> Node {
        let symbol = self.db.interner.intern(text);
        let ty = self.text_ty();
        self.node(Kind::Str(symbol), ty)
    }

    fn reference(&mut self, to: TyId) -> TyId {
        let origin = self.db.types.erased;
        self.intern(TyKind::Ref { mutable: false, origin, to })
    }

    /// `&str`
    pub fn text_ty(&mut self) -> TyId {
        let text = self.intern(TyKind::Str);
        self.reference(text)
    }

    fn type_ty(&mut self) -> TyId {
        self.intern(TyKind::Type(Bounds::default()))
    }

    fn ty(&mut self, ty: TyId) -> Node {
        let ty = self.db.types.as_value(ty);
        let type_ty = self.type_ty();
        self.node(Kind::Type(ty), type_ty)
    }

    fn number(&mut self, value: i128, ty: TyKind) -> Node {
        let ty = self.intern(ty);
        self.node(Kind::Int(value), ty)
    }

    pub fn small(&mut self, value: u32) -> Node {
        self.number(value.into(), TyKind::Int { signed: false, bits: 32 })
    }

    fn count(&mut self, value: usize) -> Node {
        self.number(value as i128, TyKind::Size { signed: false })
    }

    /// The bits of `value`, which types can hold, as an `i64`.
    fn bits(&mut self, value: i128) -> Node {
        self.number((value as i64).into(), TyKind::Int { signed: true, bits: 64 })
    }

    pub fn flag(&mut self, value: bool) -> Node {
        let ty = self.intern(TyKind::Bool);
        self.node(Kind::Bool(value), ty)
    }

    /// `&[elems]` as a slice, whose elements are each an `of`.
    pub fn slice(&mut self, of: Of, elems: Vec<Node>) -> Node {
        let of = self.ty_of(of);
        let len = self.db.types.intern_value(Value::constant(elems.len() as i128));
        let array_ty = self.intern(TyKind::Array(of, len));
        let array = self.node(Kind::Array(elems), array_ty);
        let ref_ty = self.reference(array_ty);
        let borrow = self.node(Kind::Borrow { mutable: false, place: array }, ref_ty);
        let slice_ty = self.intern(TyKind::Slice(of));
        let ty = self.reference(slice_ty);
        self.node(Kind::Coerce { how: Coercion::Slice, value: borrow }, ty)
    }

    /// The `Attrs` of what the attributes `values` are before. `subst` gives the arguments of
    /// what declares it.
    fn attrs(&mut self, values: &[Option<FnRef>], subst: &Subst) -> Node {
        if values.is_empty() {
            let ty = self.ty_of(Of::Core("Attrs"));
            return match self.db.core_path(&["reflect", "NO_ATTRS"]) {
                Some(def) => self.node(Kind::Const(FnRef { def, args: List::EMPTY }), ty),
                None => self.missing("reflect::NO_ATTRS".to_string()),
            };
        }
        let mut out = Vec::with_capacity(values.len());
        for &of in values {
            let Some(of) = of else {
                let ty = self.ty_of(Of::Core("Attrs"));
                return self.node(Kind::Error, ty);
            };
            let args = self.db.put_in(subst, of.args);
            let own = self.db.solid(FnRef { args, ..of });
            let ret = self.db.body(own.def).ret;
            let ty = self.db.member_subst(own.def, own.args).ty(self.db, None, ret);
            let ty = self.db.types.erase(ty);
            let ty = known(self.db, ty);
            self.compute(own, of);
            let place = self.node(Kind::Const(own), ty);
            let to = self.reference(ty);
            let value = self.node(Kind::Borrow { mutable: false, place }, to);
            let object = self.object_ty();
            let value = self.node(Kind::Coerce { how: Coercion::Object, value }, object);
            let fields = [("ty", self.ty(ty)), ("value", value)];
            out.push(self.structure("Attr", &fields));
        }
        let fields = [("all", self.slice(Of::Core("Attr"), out))];
        self.structure("Attrs", &fields)
    }

    /// Computes `own`, the attribute `of` with its arguments. What is wrong with it is for the
    /// type that is described.
    fn compute(&mut self, own: FnRef, of: FnRef) {
        let before = self.db.late_count();
        let is_known = self.db.value_of(Code::Fn(own)).is_some();
        if is_known || (own == of) || !self.db.late_error_since(before) {
            return;
        }
        if let What::Type(ty) = self.what {
            let (file, span) = (self.db.def(of.def).file, self.db.def_span(of.def));
            let text = format!("this is for `{}`", self.db.show(ty));
            self.db.note(file, span, text);
        }
    }

    /// The type that an `Attr` holds its value as.
    fn object_ty(&mut self) -> TyId {
        let field = self.db.core_path(&["reflect", "Attr"]).zip(self.index("Attr", "value"));
        match field {
            Some((def, index)) => {
                let ty = self.db.fields(def).fields[index as usize].ty;
                self.db.types.erase(ty)
            }
            None => self.intern(TyKind::Void),
        }
    }

    /// An `Option` of an `of`.
    pub fn optional(&mut self, of: Of, value: Option<Node>) -> Node {
        let of = self.ty_of(of);
        let Some(def) = self.db.core_def("Option") else { return self.missing("Option".to_string()) };
        let args = self.db.types.list_of(&[Arg::Ty(of)]);
        let ty = self.intern(TyKind::Named { def, args });
        match value {
            Some(value) => self.node(Kind::Coerce { how: Coercion::Success, value }, ty),
            // `none` is the first of its variants.
            None => self.node(Kind::Union { variant: 0, payload: None }, ty),
        }
    }

    // ---------------------------------------------------------------------
    // Types

    /// The `TypeInfo` of `ty`.
    fn info(&mut self, ty: TyId) -> Node {
        let primitive = match self.db.types.kind(ty) {
            TyKind::Bool => Some("bool"),
            TyKind::Char => Some("char"),
            TyKind::Void => Some("void"),
            TyKind::Never => Some("never"),
            TyKind::Size { signed: true } => Some("isize"),
            TyKind::Size { signed: false } => Some("usize"),
            TyKind::Float { bits: 32 } => Some("f32"),
            TyKind::Float { .. } => Some("f64"),
            _ => None,
        };
        if let Some(name) = primitive {
            let own = self.variant("Primitive", name, None);
            return self.of_kind("primitive", own);
        }
        match self.db.types.kind(ty) {
            TyKind::Int { signed, bits } => {
                let fields = [("signed", self.flag(signed)), ("bits", self.small(bits.into()))];
                let own = self.structure("IntInfo", &fields);
                let own = self.variant("Primitive", "int", Some(own));
                self.of_kind("primitive", own)
            }
            TyKind::Named { def, args } => self.declared(ty, def, args),
            TyKind::Record { union: true, .. } => self.union(ty, None),
            TyKind::Record { .. } => self.structs(ty, None),
            TyKind::Closure { .. } => self.structs(ty, None),
            TyKind::Array(elem, len) => {
                let len = self.db.types.value(len).as_constant().unwrap_or(0);
                let fields = [("elem", self.ty(elem)), ("len", self.count(len as usize))];
                let own = self.structure("ArrayInfo", &fields);
                self.of_kind("array_type", own)
            }
            TyKind::Simd(elem, lanes) => {
                let lanes = self.db.types.value(lanes).as_constant().unwrap_or(0);
                let fields = [("elem", self.ty(elem)), ("lanes", self.count(lanes as usize))];
                let own = self.structure("SimdInfo", &fields);
                self.of_kind("simd_type", own)
            }
            TyKind::Pattern { base, .. } => {
                let ranges = sets::ranges(self.db, ty).unwrap_or_default();
                let range = |(start, end): sets::Known| {
                    let fields = [("first", self.bits(start)), ("last", self.bits(end - 1))];
                    self.structure("PatternRange", &fields)
                };
                let ranges = ranges.into_iter().map(range).collect();
                let ranges = self.slice(Of::Core("PatternRange"), ranges);
                let fields = [("base", self.ty(base)), ("ranges", ranges)];
                let own = self.structure("PatternInfo", &fields);
                self.of_kind("pattern_type", own)
            }
            TyKind::Slice(elem) => {
                let own = self.ty(elem);
                self.of_kind("slice_type", own)
            }
            TyKind::Own(to) => {
                let own = self.ty(to);
                self.of_kind("own_type", own)
            }
            TyKind::Ref { mutable, to, .. } => self.pointer("ref_type", mutable, to),
            TyKind::Raw { mutable, to } => self.pointer("raw_type", mutable, to),
            TyKind::Fn { .. } => self.function(ty),
            TyKind::FnDef { def, args } => {
                let pointer = closures::declared_pointer(self.db, None, def, args);
                let pointer = self.db.types.erase(pointer);
                self.function(pointer)
            }
            TyKind::Str => self.variant("TypeInfo", "str_type", None),
            TyKind::Module => self.variant("TypeInfo", "module_type", None),
            TyKind::Any { traits, .. } => {
                let traits = self.db.types.list(traits).to_vec();
                let own = self.constraint(&traits);
                self.of_kind("any_type", own)
            }
            TyKind::Type(bounds) => {
                let traits = self.db.types.list(bounds.traits).to_vec();
                let own = self.constraint(&traits);
                self.of_kind("type_type", own)
            }
            TyKind::Opaque { .. } => {
                let bounds = traits::bounds_of(self.db, None, ty).unwrap_or_default();
                let traits = self.db.types.list(bounds.traits).to_vec();
                let own = self.constraint(&traits);
                self.of_kind("some_type", own)
            }
            _ => {
                // An associated type of what a `some(...)` stands for is that of what
                // stands there.
                let own = known(self.db, ty);
                match own == ty {
                    true => {
                        let shown = self.db.show(ty);
                        self.missing(format!("reflect::TypeInfo for `{shown}`"))
                    }
                    false => self.info(own),
                }
            }
        }
    }

    fn pointer(&mut self, name: &str, mutable: bool, to: TyId) -> Node {
        let fields = [("to", self.ty(to)), ("mutable", self.flag(mutable))];
        let own = self.structure("RefInfo", &fields);
        self.of_kind(name, own)
    }

    fn declared(&mut self, ty: TyId, def: DefId, args: List<Arg>) -> Node {
        if self.db.core_name(def) == Some("Option")
            && let Some(&Arg::Ty(of)) = self.db.types.list(args).first()
        {
            let own = self.ty(of);
            return self.of_kind("optional_type", own);
        }
        match self.db.def(def).kind {
            DefKind::ForeignType => {
                let name = self.db.canonical_path(def);
                let own = self.text(&name);
                self.of_kind("foreign_type", own)
            }
            DefKind::Union => self.union(ty, Some((def, args))),
            _ => self.structs(ty, Some((def, args))),
        }
    }

    /// The name and the arguments of a declared type, or of one that has none.
    fn names(&mut self, named: Option<(DefId, List<Arg>)>) -> (Node, Node) {
        let Some((def, args)) = named else {
            return (self.text(""), self.slice(Of::Core("TypeArg"), Vec::new()));
        };
        let name = self.db.canonical_path(def);
        (self.text(&name), self.args(args))
    }

    fn args(&mut self, args: List<Arg>) -> Node {
        let mut out = Vec::new();
        for arg in self.db.types.list(args).to_vec() {
            out.push(match arg {
                Arg::Ty(ty) => {
                    let ty = self.ty(ty);
                    self.variant("TypeArg", "ty", Some(ty))
                }
                Arg::Value(value) => {
                    let value = self.db.types.value(value).as_constant().unwrap_or(0);
                    let value = self.bits(value);
                    self.variant("TypeArg", "value", Some(value))
                }
                // No origin is known at compile time.
                Arg::Origin(_) => continue,
            });
        }
        self.slice(Of::Core("TypeArg"), out)
    }

    /// The fields of `ty` that are seen, each with its index and its type, and how many
    /// are not. The variants of a tagged union all are, also where nothing can name it
    /// (spec 7.8.5).
    fn seen(&mut self, ty: TyId) -> (Vec<(u32, Field, TyId)>, usize) {
        let held = kinds::held_by_value(self.db, None, ty);
        let names: Vec<(Field, bool)> = match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => {
                let fields = self.db.fields(def);
                let all = (self.db.def(def).kind == DefKind::Union) && !fields.raw;
                let fields = fields.fields.iter();
                fields
                    .map(|field| (field.name, all || self.db.visible(field.vis, self.from)))
                    .collect()
            }
            TyKind::Record { fields, .. } => self
                .db
                .types
                .list(fields)
                .iter()
                .map(|&(name, _)| (name, true))
                .collect(),
            // The captures of a closure are its own.
            _ => return (Vec::new(), held.len()),
        };
        let all = names.into_iter().zip(held).enumerate();
        let count = all.len();
        let seen = all.filter(|(_, ((_, visible), _))| *visible);
        let seen: Vec<_> = seen.map(|(index, ((name, _), ty))| (index as u32, name, ty)).collect();
        let hidden = count - seen.len();
        (seen, hidden)
    }

    fn fields(&mut self, owner: TyId, seen: &[(u32, Field, TyId)]) -> Node {
        let mut out = Vec::with_capacity(seen.len());
        let (attributes, subst) = self.attributes_of(owner);
        for &(index, name, ty) in seen {
            let name = self.db.show_field(name);
            let fields = [
                ("name", self.text(&name)),
                ("ty", self.ty(ty)),
                ("attrs", self.attrs(attributes.of_part(index as usize), &subst)),
                ("owner", self.ty(owner)),
                ("index", self.count(index as usize)),
            ];
            out.push(self.structure("Field", &fields));
        }
        self.slice(Of::Core("Field"), out)
    }

    /// The `Attrs` of the type `ty` itself.
    fn attrs_of(&mut self, ty: TyId) -> Node {
        let (attributes, subst) = self.attributes_of(ty);
        self.attrs(&attributes.own, &subst)
    }

    /// The attributes in the declaration of `ty`, with what its parameters are.
    fn attributes_of(&mut self, ty: TyId) -> (Rc<Attributes>, Subst) {
        match self.db.types.kind(ty) {
            TyKind::Named { def, args } => (self.db.attributes(def), Subst::of(def, args)),
            _ => Default::default(),
        }
    }

    /// A struct, a tuple, or a closure.
    fn structs(&mut self, ty: TyId, named: Option<(DefId, List<Arg>)>) -> Node {
        let (seen, hidden) = self.seen(ty);
        let is_tuple = !seen.is_empty() && seen.iter().all(|(_, name, _)| matches!(name, Field::Index(_)));
        let kind = match self.db.types.kind(ty) {
            TyKind::Named { .. } => "named",
            TyKind::Closure { .. } => "closure",
            _ if is_tuple => "tuple",
            _ => "anonymous",
        };
        let kind = self.variant("StructKind", kind, None);
        let (name, args) = self.names(named);
        let backing = named.and_then(|(def, _)| self.db.fields(def).backing);
        let packed = backing.map(|backing| self.packed(ty, backing, &seen));
        let fields = [
            ("name", name),
            ("kind", kind),
            ("args", args),
            ("fields", self.fields(ty, &seen)),
            ("hidden", self.count(hidden)),
            ("packed", self.optional(Of::Core("PackedInfo"), packed)),
            ("attrs", self.attrs_of(ty)),
        ];
        let own = self.structure("StructInfo", &fields);
        self.of_kind("struct_type", own)
    }

    fn packed(&mut self, ty: TyId, backing: TyId, seen: &[(u32, Field, TyId)]) -> Node {
        let shown: HashSet<u32> = seen.iter().map(|&(index, ..)| index).collect();
        let mut offset = 0;
        let mut bits = Vec::with_capacity(seen.len());
        for (index, held) in kinds::held_by_value(self.db, None, ty).into_iter().enumerate() {
            let width = kinds::packed_width(self.db, held).unwrap_or(0);
            if shown.contains(&(index as u32)) {
                let fields = [("offset", self.small(offset)), ("width", self.small(width))];
                bits.push(self.structure("BitRange", &fields));
            }
            offset += width;
        }
        let fields = [
            ("backing", self.ty(backing)),
            ("bits", self.slice(Of::Core("BitRange"), bits)),
        ];
        self.structure("PackedInfo", &fields)
    }

    fn union(&mut self, ty: TyId, named: Option<(DefId, List<Arg>)>) -> Node {
        let (seen, hidden) = self.seen(ty);
        let (is_raw, is_open) = match named {
            Some((def, _)) => (self.db.fields(def).raw, self.db.fields(def).open),
            None => (false, false),
        };
        let mut tag = None;
        let mut tags = Vec::new();
        if !is_raw {
            let (tag_ty, values) = glue::tags(self.db, ty);
            tag = Some(self.ty(tag_ty));
            tags = seen
                .iter()
                .map(|&(index, ..)| self.bits(values[index as usize]))
                .collect();
        }
        let kind = self.variant("UnionKind", if named.is_some() { "named" } else { "anonymous" }, None);
        let (name, args) = self.names(named);
        let type_ty = self.type_ty();
        let i64_ty = self.intern(TyKind::Int { signed: true, bits: 64 });
        let fields = [
            ("name", name),
            ("kind", kind),
            ("args", args),
            ("fields", self.fields(ty, &seen)),
            ("hidden", self.count(hidden)),
            ("tag", self.optional(Of::Ty(type_ty), tag)),
            ("tags", self.slice(Of::Ty(i64_ty), tags)),
            ("open", self.flag(is_open)),
            ("attrs", self.attrs_of(ty)),
        ];
        let own = self.structure("UnionInfo", &fields);
        self.of_kind("union_type", own)
    }

    /// The function type `ty`.
    fn function(&mut self, ty: TyId) -> Node {
        let TyKind::Fn { marks, params, ret } = self.db.types.kind(ty) else {
            unreachable!("it is a function type")
        };
        let mut origins = Vec::new();
        origins_in(&self.db.types, ret, &mut origins);
        let of_param = |part: &OriginPart| matches!(part, OriginPart::Fresh { .. } | OriginPart::Place { .. });
        let borrows = origins.iter().any(of_param);
        let params: Vec<TyId> = self.db.types.list(params).to_vec();
        let params = params.into_iter().map(|param| self.ty(param)).collect();
        let type_ty = self.type_ty();
        let str_ty = self.intern(TyKind::Str);
        let text_ty = self.reference(str_ty);
        let abi = marks.abi.map(|abi| self.db.text(abi).to_string());
        let abi = abi.map(|abi| self.text(&abi));
        let fields = [
            ("params", self.slice(Of::Ty(type_ty), params)),
            ("ret", self.ty(ret)),
            // Every call of one with a calling convention is `unsafe`.
            ("is_unsafe", self.flag(marks.is_unsafe || marks.abi.is_some())),
            ("abi", self.optional(Of::Ty(text_ty), abi)),
            ("borrows", self.flag(borrows)),
        ];
        let own = self.structure("FnInfo", &fields);
        self.of_kind("fn_type", own)
    }

    // ---------------------------------------------------------------------
    // Constraints

    fn constraint(&mut self, traits: &[TraitRefId]) -> Node {
        let traits = traits.iter().map(|&id| self.trait_info(id)).collect();
        let fields = [("traits", self.slice(Of::Core("TraitInfo"), traits))];
        self.structure("ConstraintInfo", &fields)
    }

    fn trait_info(&mut self, id: TraitRefId) -> Node {
        let of = self.db.types.trait_ref(id);
        let whole = self.alone(of);
        // What implements it is not known, and is in no argument that is written.
        let supers = traits::supertraits(self.db, None, of, whole);
        let supers = supers.into_iter().map(|of| self.alone(of)).collect::<Vec<_>>();
        let supers = supers.into_iter().map(|ty| self.ty(ty)).collect();
        let type_ty = self.type_ty();
        let name = self.db.canonical_path(of.def);
        let attributes = self.db.attributes(of.def);
        let fields = [
            ("name", self.text(&name)),
            ("args", self.args(of.args)),
            ("supers", self.slice(Of::Ty(type_ty), supers)),
            ("decls", self.decls(Owner::Ty(whole))),
            ("attrs", self.attrs(&attributes.own, &Subst::default())),
        ];
        self.structure("TraitInfo", &fields)
    }

    /// `type(of)`
    fn alone(&mut self, of: TraitRef) -> TyId {
        let id = self.db.types.intern_trait_ref(of);
        let traits = self.db.types.list_of(&[id]);
        self.intern(TyKind::Type(Bounds { traits, outlives: List::EMPTY }))
    }
}
