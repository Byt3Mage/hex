//! Tests of reflection: the tables against `core/reflect.hxl`, a description of
//! every kind of type, which fields each module sees, `Layout`s, and
//! `@typeinfo`, `@layout`, `@typeid` and `@typename` in lowered code.

use super::{Value, declared_fields, describe, layout, tables, type_info_ty};
use crate::{
    db::Db,
    resolve::{DefId, DefKind, PackageId},
    sema::{
        display,
        items::AdtKind,
        test_support::{app, item, probe},
        ty::{List, TyId, TyKind},
    },
};

/// The module at the root of `package`.
fn root(db: &mut Db, package: PackageId) -> DefId {
    db.package_items(package).root
}

/// A reflected value written out: a union as `variant: payload`, a struct
/// as `{ field: value, .. }`, a type by its name, an attribute's value
/// by its type after `&`. The private fields of a `Field`, a `Decl` and a
/// `TraitInfo`, and every empty `attrs`, are left out (see `show_all`).
fn show(db: &mut Db, value: &Value) -> String {
    show_with(db, value, false)
}

/// `show`, with the private fields too.
fn show_all(db: &mut Db, value: &Value) -> String {
    show_with(db, value, true)
}

fn show_with(db: &mut Db, value: &Value, all: bool) -> String {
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
        Value::Type(ty) => display::show(db, *ty),
        Value::Slice { items, .. } => {
            let items: Vec<String> = items.iter().map(|item| show_with(db, item, all)).collect();
            format!("[{}]", items.join(", "))
        }
        Value::Struct { ty, fields } => {
            let names = declared_fields(db, *ty);
            let private: &[&str] = match db.types.kind(*ty) {
                TyKind::Named { def, .. } => match db.def(def).name.map(|name| db.name(name).to_string()).as_deref() {
                    Some("Field") => &["owner", "index"],
                    Some("Decl") => &["from", "item"],
                    Some("TraitInfo") => &["of"],
                    _ => &[],
                },
                _ => &[],
            };
            let parts: Vec<String> = names
                .iter()
                .zip(fields.iter())
                .filter(|((name, _), _)| all || !private.contains(&name.as_str()))
                .filter(|((name, _), field)| {
                    all || (name != "attrs") || !matches!(field, Value::Slice { items, .. } if items.is_empty())
                })
                .map(|((name, _), field)| format!("{name}: {}", show_with(db, field, all)))
                .collect();
            format!("{{ {} }}", parts.join(", "))
        }
        Value::Union { ty, tag, payload } => {
            let variant = declared_fields(db, *ty)[*tag as usize].0.clone();
            format!("{variant}: {}", show_with(db, payload, all))
        }
        Value::Optional { value, .. } => match value {
            Some(value) => show_with(db, value, all),
            None => "null".to_string(),
        },
        Value::AnyRef { of, .. } => format!("&{}", display::show(db, *of)),
        Value::Module(of) => format!("module {}", display::def_name(db, *of)),
        Value::Void => "void".to_string(),
    }
}

/// The descriptions of `probe`'s parameter types in `src`, seen from the
/// package's root module.
fn described(src: &str) -> Vec<String> {
    let (mut db, package, tys) = probe(src);
    let module = root(&mut db, package);
    tys.iter()
        .map(|&ty| {
            let value = describe(&mut db, ty, module).expect("reflection's tables are valid");
            show(&mut db, &value)
        })
        .collect()
}

/// The layouts of `probe`'s parameter types in `src`.
fn layouts(src: &str) -> Vec<String> {
    let (mut db, _, tys) = probe(src);
    tys.iter()
        .map(|&ty| {
            let value = layout(&mut db, ty).expect("reflection's tables are valid");
            show(&mut db, &value)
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

    // Every core struct a description or a layout can hold, found from the
    // payloads.
    let mut pending: Vec<TyId> = variants.iter().map(|&(_, ty)| ty).collect();
    pending.push(super::layout_ty(&mut db));
    pending.push(super::decl_ty(&mut db));
    let mut structs: Vec<(String, TyId)> = Vec::new();
    let mut unions: Vec<TyId> = vec![info];
    while let Some(ty) = pending.pop() {
        match db.types.kind(ty) {
            TyKind::Named { def, .. } if (db.def(def).kind == DefKind::Union) && !unions.contains(&ty) => {
                unions.push(ty);
                pending.extend(declared_fields(&mut db, ty).into_iter().map(|(_, field)| field));
            }
            TyKind::Ref { to, .. } | TyKind::Slice(to) | TyKind::Optional(to) => pending.push(to),
            // `Attr` is written whole for each attribute (`reflect::check_attr`),
            // not filled by rows.
            TyKind::Named { def, .. } if (db.def(def).kind == DefKind::Struct) && (def != db.lang.attr) => {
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

// rule: 7.8.5, 7.8.6
#[test]
fn structs_list_their_fields_by_type() {
    assert_eq!(
        described("struct P { pub a: u8, pub b: &int, pub c: u16 } fn probe(p: P, t: struct { bool, f32 }) {}"),
        [
            "struct_type: { name: \"app::P\", kind: Named, args: [], fields: [\
             { name: \"a\", ty: u8 }, { name: \"b\", ty: &i64 }, { name: \"c\", ty: u16 }], hidden: 0 }",
            "struct_type: { name: \"\", kind: Tuple, args: [], fields: [\
             { name: \"0\", ty: bool }, { name: \"1\", ty: f32 }], hidden: 0 }",
        ]
    );
}

// rule: 7.8.6
#[test]
fn a_named_type_gives_its_path_and_arguments() {
    let src = "mod shapes { pub struct Grid(T: type, N: int) { pub cells: [T; N] } }
               fn probe(g: shapes::Grid(u8, 4), l: List(int)) {}";
    let found = described(src);
    assert_eq!(
        found[0],
        "struct_type: { name: \"app::shapes::Grid\", kind: Named, args: [ty: u8, value: 4], fields: [\
         { name: \"cells\", ty: [u8; 4] }], hidden: 0 }"
    );
    assert_eq!(
        found[1],
        "struct_type: { name: \"List\", kind: Named, args: [ty: i64], fields: [], hidden: 2 }"
    );
}

#[test]
fn anonymous_structs_and_unions_say_so() {
    assert_eq!(
        described("fn probe(s: struct { x: u8 }, u: union { a: u8, b }) {}"),
        [
            "struct_type: { name: \"\", kind: Anonymous, args: [], fields: [{ name: \"x\", ty: u8 }], hidden: 0 }",
            "union_type: { name: \"\", kind: Anonymous, args: [], fields: [\
             { name: \"a\", ty: u8 }, { name: \"b\", ty: void }], hidden: 0 }",
        ]
    );
}

#[test]
fn unions_enums_and_arrays() {
    assert_eq!(
        described(
            "union U { pub r: &int, pub n: u8 }
             enum(u8) E { A = 1, B = 7 }
             fn probe(u: U, e: E, a: [u16; 3]) {}"
        ),
        [
            "union_type: { name: \"app::U\", kind: Named, args: [], fields: [\
             { name: \"r\", ty: &i64 }, { name: \"n\", ty: u8 }], hidden: 0 }",
            "enum_type: { name: \"app::E\", kind: Named, backing: u8, variants: [\
             { name: \"A\", value: 1 }, { name: \"B\", value: 7 }] }",
            "array_type: { elem: u16, len: 3 }",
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
                 f: &any(Show), i: never,
             ) {}"
        ),
        [
            "primitive: I32",
            "ref_type: { to: [u8], mutable: true }",
            "optional_type: &str",
            "raw_type: bool",
            "fn_type: { params: [i64, char], ret: f64 }",
            "ref_type: { to: any(Show), mutable: false }",
            "primitive: Never",
        ]
    );
}

#[test]
fn unsized_types_and_type_are_described() {
    let (mut db, package, tys) =
        probe("trait Show { fn show(s: &Self): int; } fn probe(a: &[u8], b: &str, c: &any(Show)) {}");
    let module = root(&mut db, package);
    let mut found = Vec::new();
    for ty in tys {
        let TyKind::Ref { to, .. } = db.types.kind(ty) else { unreachable!("references") };
        let value = describe(&mut db, to, module).expect("reflection's tables are valid");
        found.push(show(&mut db, &value));
    }
    let type_ty = db.types.intern(TyKind::Type(List::EMPTY));
    let value = describe(&mut db, type_ty, module).expect("reflection's tables are valid");
    found.push(show(&mut db, &value));
    assert_eq!(
        found,
        [
            "slice_type: u8",
            "str_type: void",
            "any_type: { traits: [{ name: \"app::Show\", args: [], supers: [], decls: [{ name: \"show\", kind: func: \
             { generic: true, params: [{ name: \"s\", is_comptime: false, ty: null }], ret: null } }] }] }",
            "type_type: { traits: [] }"
        ]
    );
}

#[test]
fn a_type_that_reaches_itself_is_described_one_level_deep() {
    assert_eq!(
        described("struct Node { pub value: int, pub next: ?&Node } fn probe(n: Node) {}"),
        ["struct_type: { name: \"app::Node\", kind: Named, args: [], fields: [\
          { name: \"value\", ty: i64 }, { name: \"next\", ty: ?&Node }], hidden: 0 }"]
    );
}

// rule: 7.8.5
#[test]
fn each_module_sees_the_fields_it_can_name_and_counts_the_rest() {
    let src = "mod shapes {
                   pub struct Open { pub x: int, hidden: int, also: bool }
               }
               fn probe(o: shapes::Open) {}";
    let (mut db, package, tys) = probe(src);
    let outside = root(&mut db, package);
    let inside = item(&mut db, package, "shapes");
    let open = tys[0];
    let value = describe(&mut db, open, outside).expect("reflection's tables are valid");
    assert_eq!(
        show(&mut db, &value),
        "struct_type: { name: \"app::shapes::Open\", kind: Named, args: [], fields: [\
         { name: \"x\", ty: i64 }], hidden: 2 }"
    );
    let value = describe(&mut db, open, inside).expect("reflection's tables are valid");
    assert_eq!(
        show(&mut db, &value),
        "struct_type: { name: \"app::shapes::Open\", kind: Named, args: [], fields: [\
         { name: \"x\", ty: i64 }, { name: \"hidden\", ty: i64 }, { name: \"also\", ty: bool }], hidden: 0 }"
    );
}

// rule: 7.8.7
#[test]
fn fields_record_their_owner_and_position() {
    let src = "mod m { pub struct S { a: int, pub b: bool } }
               fn probe(s: m::S) {}";
    let (mut db, package, tys) = probe(src);
    let module = root(&mut db, package);
    let value = describe(&mut db, tys[0], module).expect("reflection's tables are valid");
    assert_eq!(
        show_all(&mut db, &value),
        "struct_type: { name: \"app::m::S\", kind: Named, args: [], fields: [\
         { name: \"b\", ty: bool, attrs: [], owner: S, index: 1 }], hidden: 1, attrs: [] }"
    );
}

// rule: 7.8.16
#[test]
fn descriptions_list_user_attributes_in_source_order() {
    let src = "struct Tag { n: int } impl Attribute for Tag {}
               struct Max(N: int) {} impl<N: int> Attribute for Max(N) {}
               [[Tag { n: 1 }]] [[Tag { n: 2 }, Max(3) {}]]
               struct P(N: int) { [[Max(N) {}]] pub a: int }
               enum E { [[Tag { n: 4 }]] A, B }
               fn probe(p: P(7), e: E) {}";
    assert_eq!(
        described(src),
        [
            "struct_type: { name: \"app::P\", kind: Named, args: [value: 7], fields: [\
             { name: \"a\", ty: i64, attrs: [{ ty: Max(7), value: &Max(7) }] }], hidden: 0, \
             attrs: [{ ty: Tag, value: &Tag }, { ty: Tag, value: &Tag }, { ty: Max(3), value: &Max(3) }] }",
            "enum_type: { name: \"app::E\", kind: Named, backing: i64, variants: [\
             { name: \"A\", value: 0, attrs: [{ ty: Tag, value: &Tag }] }, { name: \"B\", value: 1 }] }",
        ]
    );
}

// rule: 7.7.19
#[test]
fn layouts_give_size_alignment_and_the_tag() {
    assert_eq!(
        layouts("union U { r: &int, n: u8 } fn probe(a: struct { u8, &int, u16 }, u: U, o: ?u8, r: ?&int) {}"),
        [
            "{ size: 24, align: 8, tag_offset: null }",
            "{ size: 16, align: 8, tag_offset: 0 }",
            "{ size: 8, align: 4, tag_offset: null }",
            "{ size: 8, align: 8, tag_offset: null }",
        ]
    );
}

/// The text of the body of `name` in `src`, which must compile.
fn lowered(src: &str, name: &str) -> String {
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
    let errors: Vec<String> = program.diagnostics.iter().map(|d| format!("{:?}", d.kind)).collect();
    assert_eq!(errors, Vec::<String>::new(), "{src}");
    let body = db.checked_body(id).expect("the instance passes its checks");
    crate::mir::fmt::body(&mut db, &body)
}

// rule: 7.7.19
#[test]
fn layout_typeid_and_typename_lower_to_constants() {
    let text = lowered(
        "fn name<T>(): &str { @typename(T) }
         fn probe(): Layout {
             let n = name<List(int)>();
             let id = @typeid([u8; 4]);
             @layout([u8; 4])
         }",
        "probe",
    );
    assert!(text.contains("const layout [u8; 4]"), "{text}");
    assert!(text.contains("const typeid [u8; 4]"), "{text}");
    let text = lowered("fn probe(): &str { @typename(List(int)) }", "probe");
    assert!(text.contains("const \"List(i64)\""), "{text}");
}

// rule: 5.6.4, 5.6.5
#[test]
fn run_time_code_reads_parts_of_a_description_as_constants() {
    let text = lowered(
        "struct P { pub a: u8, pub b: int }
         fn probe(): int { @typeinfo(P).struct_type!.fields.len() }",
        "probe",
    );
    assert!(!text.contains("typeinfo"), "{text}");
    let text = lowered(
        "struct P { pub a: u8, pub b: int }
         fn probe(): &str { @typeinfo(P).struct_type!.fields[1].name }",
        "probe",
    );
    assert!(!text.contains("typeinfo"), "{text}");
}

// rule: 5.6.5
#[test]
fn functions_with_comptime_only_parts_run_only_at_compile_time() {
    // Each body holds types as values, so it runs only at compile time,
    // and neither is a root of the package, compiled for run time.
    let (mut db, package) = app("pub fn pick(i: int): type { if i == 0 { int } else { u8 } }
         pub fn fields(): &[Field] { comptime @typeinfo(struct { a: int }).struct_type!.fields }
         const T: type = pick(1);
         pub fn main(): int { @sizeof(T) + fields().len() }");
    let errors: Vec<String> = db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect();
    assert_eq!(errors, Vec::<String>::new());
    let roots: Vec<String> = crate::mir::mono::roots(&mut db, package)
        .into_iter()
        .map(|id| crate::mir::instance::show(&mut db, id))
        .collect();
    assert_eq!(roots, ["main"]);
}

// rule: 5.6.4
#[test]
fn run_time_code_cannot_hold_a_description() {
    let (mut db, package) = app("fn probe(): int {
             let info = @typeinfo(i32);
             1
         }");
    let errors: Vec<String> = db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect();
    assert_eq!(
        errors,
        [crate::sema::errors::SemaErrorKind::ComptimeOnlyAtRunTime { ty: "TypeInfo".to_string() }.to_string()]
    );
}

#[test]
fn trait_objects_read_their_type_id_from_the_vtable() {
    let text = lowered(
        "trait Show { fn show(s: &Self): int; }
         impl Show for int { fn show(s: &Self): int { *s } }
         fn id(a: &any(Show)): TypeId { a.typeid() }
         fn probe(): bool { let x = 1; id(&x) == @typeid(int) }",
        "id",
    );
    assert!(text.contains("AnyTypeId"), "{text}");
    assert!(!text.contains("dyn #"), "{text}");
}

#[test]
fn only_core_implements_any() {
    let orphan = crate::sema::errors::SemaErrorKind::OrphanImpl.to_string();
    assert_eq!(
        crate::sema::test_support::errors("impl any { fn f(x: &Self): int { 1 } }"),
        [orphan]
    );
}

// rule: 7.8.10, 7.8.11, 7.8.12
#[test]
fn decls_describe_each_kind_of_item() {
    let src = "mod m {
                   pub fn f(a: int, comptime n: int): bool { true }
                   pub fn g(b: &str): ?int { null }
                   pub const K: int = 1;
                   pub struct S {}
                   pub mod inner {}
                   pub trait Tr {}
                   fn hidden() {}
               }";
    let (mut db, package) = app(src);
    let module = root(&mut db, package);
    let m = item(&mut db, package, "m");
    let value = super::decls(&mut db, super::Source::Module(m), module).expect("reflection's tables are valid");
    assert_eq!(
        show(&mut db, &value),
        "[{ name: \"f\", kind: func: { generic: true, params: [\
         { name: \"a\", is_comptime: false, ty: null }, { name: \"n\", is_comptime: true, ty: null }], ret: null } }, \
         { name: \"g\", kind: func: { generic: false, params: [{ name: \"b\", is_comptime: false, ty: &str }], ret: ?i64 } }, \
         { name: \"K\", kind: constant: i64 }, \
         { name: \"S\", kind: type_decl: S }, \
         { name: \"inner\", kind: module_decl: module inner }, \
         { name: \"Tr\", kind: trait_decl: type(Tr) }]"
    );
}
