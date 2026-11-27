use std::{collections::HashSet, rc::Rc};

use thiserror::Error;

use super::{
    query::QueryCache,
    ty::{Field, TyCtxt, TyId, TyKind},
};

/// Field lists for named struct and union instances, keyed by the `Adt` type id.
/// Enums are recorded with no fields.
pub type AdtFields = QueryCache<TyId, Rc<[Field]>>;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SizeError {
    #[error("type has infinite size; it contains itself by value through {} types", .cycle.len())]
    Infinite { cycle: Vec<TyId> },
    #[error("a slice must be behind a pointer or reference")]
    UnsizedSlice(TyId),
    #[error("the fields of this type have not been computed")]
    FieldsUnknown(TyId),
}

/// Checks that `ty` has a finite by-value layout. Pointers, references, and
/// function types end the walk; generic parameters, opaque results, and
/// inference variables are treated as sized leaves, so the check can run on
/// generic definitions and again on concrete instances.
pub fn check_sized(tcx: &TyCtxt, fields: &AdtFields, ty: TyId) -> Result<(), SizeError> {
    let mut checker = SizeChecker {
        tcx,
        fields,
        visiting: Vec::new(),
        done: HashSet::new(),
    };
    checker.visit(ty)
}

struct SizeChecker<'a> {
    tcx: &'a TyCtxt,
    fields: &'a AdtFields,
    visiting: Vec<TyId>,
    done: HashSet<TyId>,
}

impl SizeChecker<'_> {
    fn visit(&mut self, ty: TyId) -> Result<(), SizeError> {
        if self.done.contains(&ty) {
            return Ok(());
        }
        if let Some(start) = self.visiting.iter().position(|seen| *seen == ty) {
            return Err(SizeError::Infinite { cycle: self.visiting[start..].to_vec() });
        }
        self.visiting.push(ty);
        let result = self.visit_contents(ty);
        self.visiting.pop();
        if result.is_ok() {
            self.done.insert(ty);
        }
        result
    }

    fn visit_contents(&mut self, ty: TyId) -> Result<(), SizeError> {
        let tcx = self.tcx;
        match tcx.kind(ty) {
            TyKind::Optional(inner) => self.visit(*inner),
            TyKind::Array { elem, .. } => self.visit(*elem),
            TyKind::Slice(_) => Err(SizeError::UnsizedSlice(ty)),
            TyKind::Adt { .. } => {
                let cache = self.fields;
                let Some(fields) = cache.get(&ty) else {
                    return Err(SizeError::FieldsUnknown(ty));
                };
                for field in fields.iter() {
                    self.visit(field.ty)?;
                }
                Ok(())
            }
            TyKind::Struct(fields) | TyKind::Union(fields) => {
                for field in fields {
                    self.visit(field.ty)?;
                }
                Ok(())
            }
            TyKind::Bool
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Char
            | TyKind::Str
            | TyKind::Void
            | TyKind::Never
            | TyKind::Type { .. }
            | TyKind::Ptr(_)
            | TyKind::Ref { .. }
            | TyKind::Fn { .. }
            | TyKind::Enum { .. }
            | TyKind::Param(_)
            | TyKind::Opaque { .. }
            | TyKind::Infer(_)
            | TyKind::Error => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use crate::{
        sema::{
            def::{DefId, DefKind, DefTable, FileId},
            intern::Idx,
            query::{Begin, QueryKey, QueryStack},
            ty::{Bound, GenericArg, ParamRef},
        },
        syntax::{lexer::tokenize, parser::parse, symbol::Interner},
    };

    use super::*;

    struct Fixture {
        interner: Interner,
        defs: DefTable,
        roots: Vec<DefId>,
    }

    fn fixture(src: &str) -> Fixture {
        let lexed = tokenize(src).expect("test sources are small");
        let mut interner = Interner::new();
        let parsed = parse(src, &lexed.tokens, &mut interner);
        assert!(parsed.errors.is_empty(), "parse errors: {:?}", parsed.errors);
        let mut defs = DefTable::new();
        let roots = defs.collect_file(FileId::from_usize(0), &parsed.ast);
        Fixture { interner, defs, roots }
    }

    impl Fixture {
        fn def(&mut self, name: &str) -> DefId {
            let symbol = self.interner.intern(name);
            self.defs.find_in(&self.roots, symbol).expect("definition exists")
        }

        fn field(&mut self, name: &str, ty: TyId) -> Field {
            Field { name: self.interner.intern(name), ty }
        }
    }

    const SRC: &str = "
        struct List(T: type) { items: *[T], len: uint }
        struct Node(T: type) { val: T, next: ?*Node(T) }
        struct S { s: S }
        struct A { b: B }
        struct B { a: ?A }
        trait Eq {}
        trait Hash {}
        impl Eq for S {}
        mod m { fn f() {} }
    ";

    #[test]
    fn collects_nested_definitions() {
        let mut fx = fixture(SRC);
        assert_eq!(fx.roots.len(), 9);
        let module = fx.def("m");
        let data = fx.defs.get(module);
        assert_eq!(data.kind, DefKind::Mod);
        assert_eq!(data.children.len(), 1);
        assert_eq!(fx.defs.get(data.children[0]).parent, Some(module));
        let impl_def = fx.roots[7];
        assert_eq!(fx.defs.get(impl_def).kind, DefKind::Impl);
        assert_eq!(fx.defs.get(impl_def).name, None);
    }

    #[test]
    fn nominal_instances_intern_by_definition_and_args() {
        let mut fx = fixture(SRC);
        let list = fx.def("List");
        let mut tcx = TyCtxt::new();
        let int = tcx.common.i64;
        let first = tcx.adt(list, vec![GenericArg::Ty(int)]);
        let second = tcx.adt(list, vec![GenericArg::Ty(int)]);
        let other = tcx.adt(list, vec![GenericArg::Ty(tcx.common.bool_)]);
        assert_eq!(first, second);
        assert_ne!(first, other);
        assert_eq!(tcx.builtin("int"), Some(int));
    }

    #[test]
    fn recursive_type_through_pointer_is_finite() {
        let mut fx = fixture(SRC);
        let node = fx.def("Node");
        let mut tcx = TyCtxt::new();
        let int = tcx.common.i64;
        let node_int = tcx.adt(node, vec![GenericArg::Ty(int)]);

        let mut fields = AdtFields::new();
        assert_eq!(fields.begin(&node_int), Begin::Started);
        let pointer = tcx.ptr(node_int);
        let next_ty = tcx.optional(pointer);
        assert_eq!(tcx.adt(node, vec![GenericArg::Ty(int)]), node_int);
        let node_fields: Rc<[Field]> = Rc::from(vec![fx.field("val", int), fx.field("next", next_ty)]);
        fields.finish(node_int, node_fields);

        assert_eq!(check_sized(&tcx, &fields, node_int), Ok(()));
    }

    #[test]
    fn generic_definition_is_checked_with_rigid_params() {
        let mut fx = fixture(SRC);
        let node = fx.def("Node");
        let mut tcx = TyCtxt::new();
        let param = tcx.param(ParamRef { owner: node, index: 0 });
        let node_t = tcx.adt(node, vec![GenericArg::Ty(param)]);
        assert!(!tcx.is_concrete(node_t));

        let mut fields = AdtFields::new();
        assert_eq!(fields.begin(&node_t), Begin::Started);
        let pointer = tcx.ptr(node_t);
        let next_ty = tcx.optional(pointer);
        let node_fields: Rc<[Field]> = Rc::from(vec![fx.field("val", param), fx.field("next", next_ty)]);
        fields.finish(node_t, node_fields);

        assert_eq!(check_sized(&tcx, &fields, node_t), Ok(()));
    }

    #[test]
    fn by_value_self_reference_is_infinite() {
        let mut fx = fixture(SRC);
        let s = fx.def("S");
        let mut tcx = TyCtxt::new();
        let s_ty = tcx.adt(s, Vec::new());
        let mut fields = AdtFields::new();
        fields.finish(s_ty, Rc::from(vec![fx.field("s", s_ty)]));
        assert_eq!(
            check_sized(&tcx, &fields, s_ty),
            Err(SizeError::Infinite { cycle: vec![s_ty] })
        );
    }

    #[test]
    fn mutual_recursion_through_optional_is_infinite() {
        let mut fx = fixture(SRC);
        let a = fx.def("A");
        let b = fx.def("B");
        let mut tcx = TyCtxt::new();
        let a_ty = tcx.adt(a, Vec::new());
        let b_ty = tcx.adt(b, Vec::new());
        let optional_a = tcx.optional(a_ty);
        let mut fields = AdtFields::new();
        fields.finish(a_ty, Rc::from(vec![fx.field("b", b_ty)]));
        fields.finish(b_ty, Rc::from(vec![fx.field("a", optional_a)]));
        assert_eq!(
            check_sized(&tcx, &fields, a_ty),
            Err(SizeError::Infinite { cycle: vec![a_ty, b_ty, optional_a] })
        );
    }

    #[test]
    fn bare_slice_and_missing_fields_are_reported() {
        let mut fx = fixture(SRC);
        let list = fx.def("List");
        let mut tcx = TyCtxt::new();
        let slice = tcx.slice(tcx.common.u8);
        let fields = AdtFields::new();
        assert_eq!(check_sized(&tcx, &fields, slice), Err(SizeError::UnsizedSlice(slice)));
        let pointer = tcx.ptr(slice);
        assert_eq!(check_sized(&tcx, &fields, pointer), Ok(()));
        let list_u8 = tcx.adt(list, vec![GenericArg::Ty(tcx.common.u8)]);
        assert_eq!(
            check_sized(&tcx, &fields, list_u8),
            Err(SizeError::FieldsUnknown(list_u8))
        );
    }

    #[test]
    fn constraint_sets_are_canonical() {
        let mut fx = fixture(SRC);
        let eq = fx.def("Eq");
        let hash = fx.def("Hash");
        let mut tcx = TyCtxt::new();
        let eq_bound = Bound { trait_def: eq, args: Vec::new() };
        let hash_bound = Bound { trait_def: hash, args: Vec::new() };
        let first = tcx.type_bound(vec![eq_bound.clone(), hash_bound.clone(), eq_bound.clone()]);
        let second = tcx.type_bound(vec![hash_bound, eq_bound]);
        assert_eq!(first, second);
        assert_ne!(first, tcx.common.type_);
    }

    #[test]
    fn query_cycles_are_detected_and_reported() {
        let mut fx = fixture(SRC);
        let list = fx.def("List");
        let mut tcx = TyCtxt::new();
        let args = vec![GenericArg::Ty(tcx.common.i64)];
        let key = QueryKey::TypeFnResult { def: list, args: args.clone() };

        let mut cache: QueryCache<QueryKey, TyId> = QueryCache::new();
        let mut stack = QueryStack::new();
        assert_eq!(cache.begin(&key), Begin::Started);
        stack.push(key.clone());
        stack.push(QueryKey::Signature(list));

        assert_eq!(cache.begin(&key), Begin::Cycle);
        assert_eq!(stack.cycle(&key), vec![key.clone(), QueryKey::Signature(list)]);

        cache.abandon(&key);
        assert_eq!(cache.begin(&key), Begin::Started);
        let result = tcx.adt(list, args);
        cache.finish(key.clone(), result);
        assert_eq!(cache.begin(&key), Begin::Cached(result));
    }
}
