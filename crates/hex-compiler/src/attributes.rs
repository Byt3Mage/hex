//! User attributes, as `[[Rename { to: "id" }]]` before an item, a field, a variant, or a
//! parameter (spec 4.6.8 to 4.6.12).
//!
//! Each is a value with the parameters of the declaration that it is in (`made`), so it is
//! checked once, where it is written. Only descriptions have them (`describe`). One of a
//! type may depend on the parameters of the type, and is then computed for each set of
//! arguments that a description is made for. Any other is computed once, used or not.

use hex_syntax::{
    ast::{Ast, ExprId, ItemKind},
    list::List,
};

use crate::{
    bodies::{self, tree::FnRef},
    db::Db,
    diagnostics::Diagnostic,
    resolve::DefId,
    types::{
        items::ParamKind,
        ty::{TyId, TyKind},
    },
};

/// The attributes in one declaration: `None` for one with an error.
#[derive(Default)]
pub struct Attributes {
    /// Those of the declaration itself.
    pub own: Vec<Option<FnRef>>,
    /// Those of each of its fields, variants, or parameters in turn.
    pub parts: Vec<Vec<Option<FnRef>>>,
    pub diagnostics: Vec<Diagnostic>,
}

impl Attributes {
    pub fn of_part(&self, index: usize) -> &[Option<FnRef>] {
        self.parts.get(index).map_or(&[], Vec::as_slice)
    }
}

impl Db {
    /// Whether anything in the declaration `def` has an attribute.
    pub(crate) fn has_attributes(&mut self, def: DefId) -> bool {
        let data = *self.def(def);
        let Some(item) = data.item else { return false };
        let parsed = self.file_ast(data.file);
        let item = &parsed.ast[item];
        !item.user_attrs.is_empty() || parts(&parsed.ast, &item.kind).any(|part| !part.is_empty())
    }
}

/// The attributes of each field, variant, or parameter of `kind`, in the order of the source.
fn parts<'a>(ast: &'a Ast, kind: &'a ItemKind) -> impl Iterator<Item = List<ExprId>> + 'a {
    let (fields, params) = match kind {
        ItemKind::Struct(decl) | ItemKind::Union(decl) => (decl.fields, List::EMPTY),
        ItemKind::Fn(decl) => (List::EMPTY, decl.params),
        _ => (List::EMPTY, List::EMPTY),
    };
    let fields = ast.list(fields).iter().map(|field| field.user_attrs);
    fields.chain(ast.list(params).iter().map(|param| param.user_attrs))
}

/// The attributes in the declaration `def`.
pub(crate) fn attributes(db: &mut Db, def: DefId) -> Attributes {
    let data = *db.def(def);
    let Some(item) = data.item.filter(|_| db.has_attributes(def)) else { return Attributes::default() };
    let parsed = db.file_ast(data.file);
    let item = &parsed.ast[item];
    let void = db.types.intern(TyKind::Void);
    let mut all = vec![(item.user_attrs, Some(void))];
    all.extend(parts(&parsed.ast, &item.kind).zip(part_tys(db, def, &item.kind)));
    let (mut values, diagnostics) = bodies::attributes(db, def, &all);
    let own = values.remove(0);
    Attributes { own, parts: values, diagnostics }
}

/// The type of each field, variant, or parameter of `def`, in the order of the source.
/// `None` for one with an error.
pub(crate) fn part_tys(db: &mut Db, def: DefId, kind: &ItemKind) -> Vec<Option<TyId>> {
    match kind {
        ItemKind::Struct(_) | ItemKind::Union(_) => {
            let fields = db.fields(def);
            fields.fields.iter().map(|field| Some(field.ty)).collect()
        }
        ItemKind::Fn(decl) => {
            let parsed = db.file_ast(db.def(def).file);
            let signature = db.signature(def);
            let generics = db.generics(def);
            let mut run_time = signature.params.iter().copied();
            let mut comptime = generics.params.iter().skip(decl.generics.len());
            let params = parsed.ast.list(decl.params).iter();
            let mut tys = Vec::with_capacity(params.len());
            for param in params {
                tys.push(match param.is_comptime(&parsed.ast) {
                    false => run_time.next(),
                    true => match comptime.next().map(|param| param.kind) {
                        Some(ParamKind::Type(bounds)) => Some(db.types.intern(TyKind::Type(bounds))),
                        Some(ParamKind::Value(ty)) => Some(ty),
                        _ => None,
                    },
                });
            }
            tys
        }
        _ => Vec::new(),
    }
}
