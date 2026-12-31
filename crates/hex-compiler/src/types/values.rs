//! Which values each type has, for the values in types.

use hex_syntax::symbol::Symbol;

use super::{
    TypeErrorKind,
    items::FieldTy,
    sets,
    ty::{Arg, Field, TyId, TyKind},
    value::{Atom, Value},
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind, Vis},
};

/// The bits of a union's tag when no type is written for it (spec 5.3.2).
pub const TAG_BITS: u32 = 32;

/// A variant of an all-void union, and the value of its tag.
#[derive(Clone, Copy, Debug)]
pub struct Tag {
    pub name: Symbol,
    pub value: i128,
    pub vis: Vis,
}

/// Whether every variant of the declared union `def` is `void`, and it has a
/// tag, so it is that tag and nothing else (spec 5.3.2).
pub fn is_all_void(db: &mut Db, def: DefId) -> bool {
    if db.def(def).kind != DefKind::Union {
        return false;
    }
    let fields = db.fields(def);
    let is_void = |field: &FieldTy| db.types.kind(field.ty) == TyKind::Void;
    !fields.raw && fields.fields.iter().all(is_void)
}

/// The variants of the all-void union `ty`, declared or anonymous. `None` for
/// any other type.
pub fn tags(db: &mut Db, ty: TyId) -> Option<Vec<Tag>> {
    match db.types.kind(ty) {
        TyKind::Named { def, .. } if is_all_void(db, def) => {
            let fields = db.fields(def);
            let named = fields.fields.iter().zip(&fields.tags);
            let tag = |(field, &value): (&FieldTy, &i128)| match field.name {
                Field::Named(name) => Some(Tag { name, value, vis: field.vis }),
                Field::Index(_) => None,
            };
            Some(named.filter_map(tag).collect())
        }
        TyKind::Record { union: true, fields } => {
            let mut out = Vec::new();
            for (index, &(name, ty)) in db.types.list(fields).iter().enumerate() {
                match name {
                    Field::Named(name) if db.types.kind(ty) == TyKind::Void => {
                        out.push(Tag { name, value: index as i128, vis: Vis::Pub });
                    }
                    _ => return None,
                }
            }
            Some(out)
        }
        _ => None,
    }
}

/// The kinds of value a type can hold (spec 5.4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Int {
        least: i128,
        most: i128,
    },
    Bool,
    Char,
    /// A variant of an all-void union, as its tag.
    Tag,
}

/// The kind of value `ty` has, which is that of its base for a pattern type, or `None` when
/// a type cannot hold one.
pub fn kind_of(db: &mut Db, ty: TyId) -> Option<Kind> {
    let int = |signed: bool, bits: u32| match signed {
        true => Kind::Int {
            least: -(1i128 << (bits - 1)),
            most: (1i128 << (bits - 1)) - 1,
        },
        false => Kind::Int { least: 0, most: (1i128 << bits) - 1 },
    };
    let base = db.types.base(ty);
    match db.types.kind(base) {
        TyKind::Int { signed, bits } => Some(int(signed, bits.into())),
        TyKind::Size { signed } => Some(int(signed, db.target().word_bits())),
        TyKind::Bool => Some(Kind::Bool),
        TyKind::Char => Some(Kind::Char),
        _ => tags(db, ty).map(|_| Kind::Tag),
    }
}

/// Whether `value` is one of `ty`, for an integer type or a pattern type, or may be once the
/// parameters are known that its set names. A `bool`, a `char`, and a union's variant are
/// always written as one of theirs.
pub fn fits(db: &mut Db, value: i128, ty: TyId) -> bool {
    if let TyKind::Pattern { set, .. } = db.types.kind(ty) {
        return db.types.holds(set, value) != Some(false);
    }
    match kind_of(db, ty) {
        Some(Kind::Int { least, most }) => (least..=most).contains(&value),
        _ => true,
    }
}

/// The error for a known value in `ty` itself that is not of the type it has
/// there: an array's length, or an argument (spec 5.4.5).
pub fn misplaced(db: &mut Db, ty: TyId) -> Option<TypeErrorKind> {
    let usize_ty = db.types.intern(TyKind::Size { signed: false });
    let (args, params) = match db.types.kind(ty) {
        TyKind::Array(_, len) => (vec![Arg::Value(len)], vec![Some(usize_ty)]),
        TyKind::Pattern { base, set } => return sets::misplaced(db, base, set),
        TyKind::Simd(_, lanes) => return bad_lanes(db.types.value(lanes).as_constant()?),
        TyKind::Named { def, args } | TyKind::Call { def, args } => {
            let params = (0..args.len()).map(|index| db.value_param_ty(def, index)).collect();
            (db.types.list(args).to_vec(), params)
        }
        _ => return None,
    };
    for (arg, ty) in args.into_iter().zip(params) {
        if let (Arg::Value(id), Some(ty)) = (arg, ty)
            && let Some(value) = db.types.value(id).as_constant()
            && !fits(db, value, ty)
        {
            let ty = db.show(ty);
            return Some(TypeErrorKind::NotAValueOf { value: value.to_string(), ty });
        }
    }
    None
}

fn bad_lanes(lanes: i128) -> Option<TypeErrorKind> {
    let allowed = (1..=64).contains(&lanes) && (lanes.count_ones() == 1);
    (!allowed).then_some(TypeErrorKind::SimdLanes { lanes })
}

/// `value` as it could be written.
pub fn show(db: &Db, value: &Value) -> String {
    let mut out = String::new();
    for (index, (product, by)) in value.terms().iter().enumerate() {
        if index > 0 {
            out.push_str(if *by < 0 { " - " } else { " + " });
        } else if *by < 0 {
            out.push('-');
        }
        let size = by.unsigned_abs();
        let mut factors: Vec<String> = product.iter().map(|atom| show_atom(db, atom)).collect();
        if (size != 1) || factors.is_empty() {
            factors.insert(0, size.to_string());
        }
        out.push_str(&factors.join(" * "));
    }
    if out.is_empty() { "0".to_string() } else { out }
}

fn show_atom(db: &Db, atom: &Atom) -> String {
    match atom {
        Atom::Param(param) => db.param_name(*param),
        Atom::Var(_) => "_".to_string(),
        Atom::Call(call) => db.show_call(*call),
        Atom::Data(data) => db.name_of_data(*data),
        Atom::Op(op) => format!("({} {} {})", show(db, &op.lhs), op.op.symbol(), show(db, &op.rhs)),
    }
}
