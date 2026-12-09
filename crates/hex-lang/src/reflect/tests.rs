//! Tests of reflection: the tables against `core/reflect.hxl`, a description of
//! every kind of type, which fields each viewer sees, and `@typeinfo` and
//! `@typename` in lowered code.

use super::{InfoId, Reflection, Value, Viewer, declared_fields, tables, type_info_ty};
use crate::{
    db::Db,
    resolve::{DefKind, PackageId},
    sema::{
        display,
        items::AdtKind,
        test_support::{app, item, probe},
        ty::{List, TyId, TyKind},
    },
};

/// The module at the root of `package`.
fn root(db: &mut Db, package: PackageId) -> Viewer {
    Viewer::Module(db.package_items(package).root)
}

/// A description written out: a union as `variant: payload`, a struct as
/// `{ field: value, .. }`, a description it points at by its type's name
/// after `&`.
fn show(db: &mut Db, reflection: &Reflection, value: &Value) -> String {
    match value {
        Value::Scalar { ty, bits } => match db.types.kind(*ty) {
            TyKind::Named { def, .. } if db.def(def).kind == DefKind::Enum => {
                let AdtKind::Enum { variants, .. } = db.adt(def).kind.clone() else { unreachable!("an enum") };
                let (name, _) = variants
                    .iter()
                    .find(|(_, v)| *v as u64 == *bits)
                    .expect("a variant has these bits");
                db.name(*name).to_string()
            }
            TyKind::Prim(crate::sema::ty::Prim::Bool) => (*bits == 1).to_string(),
            _ => (*bits as i64).to_string(),
        },
        Value::Str(text) => format!("{:?}", db.name(*text)),
        Value::Info(id) => {
            let ty = reflection.list()[id.0 as usize].ty;
            format!("&{}", display::show(db, ty))
        }
        Value::Slice { items, .. } => {
            let items: Vec<String> = items.iter().map(|item| show(db, reflection, item)).collect();
            format!("[{}]", items.join(", "))
        }
        Value::Struct { ty, fields } => {
            let names = declared_fields(db, *ty);
            let parts: Vec<String> = names
                .iter()
                .zip(fields.iter())
                .map(|((name, _), field)| format!("{name}: {}", show(db, reflection, field)))
                .collect();
            format!("{{ {} }}", parts.join(", "))
        }
        Value::Union { ty, tag, payload } => {
            let variant = declared_fields(db, *ty)[*tag as usize].0.clone();
            format!("{variant}: {}", show(db, reflection, payload))
        }
        Value::Void => "void".to_string(),
    }
}

/// The descriptions of `probe`'s parameter types in `src`, seen from the
/// package's root module.
fn described(src: &str) -> Vec<String> {
    let (mut db, package, tys) = probe(src);
    let viewer = root(&mut db, package);
    let mut reflection = Reflection::default();
    let ids: Vec<InfoId> = tys
        .iter()
        .map(|&ty| {
            reflection
                .info(&mut db, ty, viewer)
                .expect("reflection's tables are valid")
                .expect("a description within the limits")
        })
        .collect();
    ids.iter()
        .map(|id| {
            let value = reflection.list()[id.0 as usize].value.clone();
            show(&mut db, &reflection, &value)
        })
        .collect()
}

#[test]
fn every_variant_and_field_of_core_has_a_row() {
    let (mut db, _) = app("");
    let info = type_info_ty(&mut db);
    let variants = declared_fields(&mut db, info);
    let declared: Vec<&str> = variants.iter().map(|(name, _)| name.as_str()).collect();
    let rows: Vec<&str> = tables::variants::KINDS.iter().map(|kind| kind.name()).collect();
    assert_eq!(declared, rows, "`TypeInfo`'s variants and `reflect::tables::variants`");

    // Every core struct a description can hold, found from the payloads.
    let mut pending: Vec<TyId> = variants.iter().map(|&(_, ty)| ty).collect();
    let mut structs: Vec<(String, TyId)> = Vec::new();
    while let Some(ty) = pending.pop() {
        match db.types.kind(ty) {
            TyKind::Ref { to, .. } | TyKind::Slice(to) => pending.push(to),
            TyKind::Named { def, .. } if db.def(def).kind == DefKind::Struct => {
                let name = db.name(db.def(def).name.expect("structs are named")).to_string();
                if !structs.iter().any(|(seen, _)| *seen == name) {
                    pending.extend(declared_fields(&mut db, ty).into_iter().map(|(_, field)| field));
                    structs.push((name, ty));
                }
            }
            _ => {}
        }
    }
    let mut fields: Vec<(String, String)> = Vec::new();
    for (name, ty) in &structs {
        for (field, _) in declared_fields(&mut db, *ty) {
            fields.push((name.clone(), field));
        }
    }
    let mut rows: Vec<(String, String)> = tables::facts::rows()
        .map(|(s, f)| (s.to_string(), f.to_string()))
        .collect();
    fields.sort();
    rows.sort();
    assert_eq!(
        fields, rows,
        "the fields of core's reflection structs and `reflect::tables::facts`"
    );
}

#[test]
fn structs_list_fields_with_their_offsets() {
    assert_eq!(
        described("struct P { a: u8, b: &int, c: u16 } fn probe(p: P, t: struct { bool, f32 }) {}"),
        [
            "struct_type: { name: \"P\", kind: Named, size: 24, align: 8, fields: [\
             { name: \"a\", ty: &u8, offset: 0 }, \
             { name: \"b\", ty: &&i64, offset: 8 }, \
             { name: \"c\", ty: &u16, offset: 16 }] }",
            "struct_type: { name: \"struct { bool, f32 }\", kind: Tuple, size: 8, align: 4, fields: [\
             { name: \"0\", ty: &bool, offset: 0 }, \
             { name: \"1\", ty: &f32, offset: 4 }] }",
        ]
    );
}

#[test]
fn anonymous_structs_and_unions_say_so() {
    assert_eq!(
        described("fn probe(s: struct { x: u8 }, u: union { a: u8, b }) {}"),
        [
            "struct_type: { name: \"struct { x: u8 }\", kind: Anonymous, size: 1, align: 1, fields: [\
             { name: \"x\", ty: &u8, offset: 0 }] }",
            "union_type: { name: \"union { a: u8, b: void }\", kind: Anonymous, size: 8, align: 4, tag_offset: 0, \
             payload_offset: 4, fields: [{ name: \"a\", ty: &u8, offset: 4 }, { name: \"b\", ty: &void, offset: 4 }] }",
        ]
    );
}

#[test]
fn unions_enums_and_arrays() {
    assert_eq!(
        described(
            "union U { r: &int, n: u8 }
             enum(u8) E { A = 1, B = 7 }
             fn probe(u: U, e: E, a: [u16; 3]) {}"
        ),
        [
            "union_type: { name: \"U\", kind: Named, size: 16, align: 8, tag_offset: 0, payload_offset: 8, fields: [\
             { name: \"r\", ty: &&i64, offset: 8 }, \
             { name: \"n\", ty: &u8, offset: 8 }] }",
            "enum_type: { name: \"E\", backing: &u8, variants: [\
             { name: \"A\", value: 1 }, { name: \"B\", value: 7 }] }",
            "array_type: { elem: &u16, len: 3, stride: 2 }",
        ]
    );
}

#[test]
fn every_other_kind_of_type() {
    assert_eq!(
        described(
            "trait Show { fn show(s: &Self): int; }
             fn probe(
                 a: i32, b: &mut [u8], c: ?&str, d: *raw bool, e: fn(int, char): f64,
                 f: &any(Show), g: List(int), h: String, i: never,
             ) {}"
        ),
        [
            "primitive: I32",
            "ref_type: { to: &[u8], mutable: true }",
            "optional_type: { elem: &&str }",
            "raw_type: { elem: &bool }",
            "fn_type: { params: [&i64, &char], ret: &f64 }",
            "ref_type: { to: &any(Show), mutable: false }",
            "struct_type: { name: \"List(i64)\", kind: Named, size: 24, align: 8, fields: [] }",
            "struct_type: { name: \"String\", kind: Named, size: 24, align: 8, fields: [] }",
            "primitive: Never",
        ]
    );
}

#[test]
fn unsized_types_and_type_are_described_without_a_size() {
    let (mut db, package, tys) =
        probe("trait Show { fn show(s: &Self): int; } fn probe(a: &[u8], b: &str, c: &any(Show)) {}");
    let viewer = root(&mut db, package);
    let mut reflection = Reflection::default();
    let mut found = Vec::new();
    for ty in tys {
        let TyKind::Ref { to, .. } = db.types.kind(ty) else { unreachable!("references") };
        let id = reflection
            .info(&mut db, to, viewer)
            .expect("reflection's tables are valid")
            .expect("a description within the limits");
        let value = reflection.list()[id.0 as usize].value.clone();
        found.push(show(&mut db, &reflection, &value));
    }
    let type_ty = db.types.intern(TyKind::Type(List::EMPTY));
    let id = reflection
        .info(&mut db, type_ty, viewer)
        .expect("reflection's tables are valid")
        .expect("a description within the limits");
    let value = reflection.list()[id.0 as usize].value.clone();
    found.push(show(&mut db, &reflection, &value));
    assert_eq!(
        found,
        [
            "slice_type: { elem: &u8 }",
            "str_type: void",
            "any_type: { traits: [\"Show\"] }",
            "type_type: void"
        ]
    );
}

#[test]
fn a_type_that_reaches_itself_points_at_its_own_description() {
    let (mut db, package, tys) = probe("struct Node { value: int, next: ?&Node } fn probe(n: Node) {}");
    let viewer = root(&mut db, package);
    let mut reflection = Reflection::default();
    let node = reflection
        .info(&mut db, tys[0], viewer)
        .expect("reflection's tables are valid")
        .expect("a description within the limits");
    // `Node`, `i64`, `?&Node` and `&Node`: the reference leads back to `Node`.
    assert_eq!(reflection.list().len(), 4);
    let Value::Union { payload, .. } = &reflection.list()[3].value else { panic!("a union value") };
    let Value::Struct { fields, .. } = payload.as_ref() else { panic!("a `RefInfo`") };
    assert_eq!(fields[0], Value::Info(node));
}

#[test]
fn each_viewer_sees_the_fields_it_can_name() {
    let src = "mod shapes {
                   pub struct Open { pub x: int, hidden: int }
                   struct Closed { a: int, pub b: int }
                   pub fn closed(): Closed { Closed { a: 1, b: 2 } }
               }
               fn probe(o: shapes::Open) {}";
    let (mut db, package, tys) = probe(src);
    let outside = root(&mut db, package);
    let shapes = item(&mut db, package, "shapes");
    let inside = Viewer::Module(shapes);
    let mut reflection = Reflection::default();
    let mut names = |db: &mut Db, ty: TyId, viewer: Viewer| -> Vec<String> {
        let id = reflection
            .info(db, ty, viewer)
            .expect("reflection's tables are valid")
            .expect("a description within the limits");
        let Value::Union { payload, .. } = reflection.list()[id.0 as usize].value.clone() else {
            panic!("a union")
        };
        let Value::Struct { fields, .. } = *payload else { panic!("a `StructInfo`") };
        let Value::Slice { items, .. } = &fields[4] else { panic!("the fields") };
        items
            .iter()
            .map(|field| {
                let Value::Struct { fields, .. } = field else { panic!("a `Field`") };
                let Value::Str(name) = fields[0] else { panic!("a name") };
                db.name(name).to_string()
            })
            .collect()
    };
    let open = tys[0];
    assert_eq!(names(&mut db, open, outside), ["x"]);
    assert_eq!(names(&mut db, open, inside), ["x", "hidden"]);
    assert_eq!(names(&mut db, open, Viewer::Everywhere), ["x"]);
    // A private type is seen only where its private fields are too.
    let closed_fn = crate::sema::items::children(&mut db, shapes)
        .iter()
        .copied()
        .find(|&def| db.def(def).kind == DefKind::Fn)
        .expect("`closed` is declared");
    let closed = db.fn_sig(closed_fn).ret;
    assert_eq!(names(&mut db, closed, Viewer::Everywhere), ["a", "b"]);
}

/// The text of the body of `name` in `src`, which must compile, and the
/// types whose descriptions the program reaching it needs.
fn lowered(src: &str, name: &str) -> (String, Vec<String>) {
    let (mut db, package) = app(src);
    let errors: Vec<String> = db
        .diagnostics(package)
        .iter()
        .map(|d| format!("{:?}", d.kind))
        .collect();
    assert_eq!(errors, Vec::<String>::new(), "{src}");
    let def = item(&mut db, package, name);
    let id = db.instances.intern(crate::mir::instance::Instance::plain(def));
    let program = crate::mir::mono::collect(&mut db, &[id]);
    let infos = program
        .infos
        .iter()
        .map(|&(ty, viewer)| {
            let seen_by = match viewer {
                Viewer::Module(_) => "Module",
                Viewer::Everywhere => "Everywhere",
            };
            format!("{} {seen_by}", display::show(&mut db, ty))
        })
        .collect();
    let body = db.checked_body(id).expect("the instance passes its checks");
    (crate::mir::fmt::body(&mut db, &body), infos)
}

// rule: 7.8.4
#[test]
fn typeinfo_and_typename_lower_to_constants() {
    let (text, infos) = lowered(
        "fn name<T>(): &str { @typename(T) }
         fn probe(): &TypeInfo {
             let n = name<List(int)>();
             @typeinfo([u8; 4])
         }",
        "probe",
    );
    assert!(text.contains("const typeinfo [u8; 4]"), "{text}");
    assert_eq!(infos, ["[u8; 4] Module"]);
    let (text, _) = lowered("fn probe(): &str { @typename(List(int)) }", "probe");
    assert!(text.contains("const \"List(i64)\""), "{text}");
}

// rule: 7.8.3, 7.8.4
#[test]
fn types_behind_vtables_are_described_for_everyone() {
    let (_, infos) = lowered(
        "trait Show { fn show(s: &Self): int; }
         impl Show for int { fn show(s: &Self): int { *s } }
         fn probe(): int { let x = 1; let a: &any(Show) = &x; a.show() }",
        "probe",
    );
    assert_eq!(infos, ["i64 Everywhere"]);
}

#[test]
fn trait_objects_read_their_description_from_the_vtable() {
    let (text, infos) = lowered(
        "trait Show { fn show(s: &Self): int; }
         impl Show for int { fn show(s: &Self): int { *s } }
         fn info(a: &any(Show)): &TypeInfo { a.type_info() }
         fn probe(): &TypeInfo { let x = 1; info(&x) }",
        "info",
    );
    assert!(text.contains("AnyTypeInfo"), "{text}");
    assert!(!text.contains("dyn #"), "{text}");
    assert_eq!(infos, Vec::<String>::new());
    let (_, infos) = lowered(
        "trait Show { fn show(s: &Self): int; }
         impl Show for int { fn show(s: &Self): int { *s } }
         fn info(a: &any(Show)): &TypeInfo { a.type_info() }
         fn probe(): &TypeInfo { let x = 1; info(&x) }",
        "probe",
    );
    assert_eq!(infos, ["i64 Everywhere"]);
}

#[test]
fn only_core_implements_any() {
    let orphan = crate::sema::errors::SemaErrorKind::OrphanImpl.to_string();
    assert_eq!(
        crate::sema::test_support::errors("impl any { fn f(x: &Self): int { 1 } }"),
        [orphan]
    );
}
