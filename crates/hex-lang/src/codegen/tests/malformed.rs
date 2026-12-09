//! A body that breaks an invariant code generation relies on, which
//! `mir::verify` lets no body reach it with, is reported as one internal
//! error, and its function is written as a placeholder.

use std::rc::Rc;

use crate::{
    codegen::{Gen, emit},
    diagnostics::DiagnosticKind,
    mir::{Instance, Rvalue, Stmt},
    sema::test_support::{app, item},
};

#[test]
fn a_malformed_body_is_one_internal_error() {
    let (mut db, package) = app("fn probe(a: i64, b: i64): i64 { (a * b) + a }");
    let def = item(&mut db, package, "probe");
    let instance = db.instances.intern(Instance::plain(def));
    // Every assignment's value becomes one only a generic body holds.
    let mut body = (*db.inlined_body(instance)).clone();
    let mut broken = 0;
    for stmt in body.blocks.iter_mut().flat_map(|block| block.stmts.iter_mut()) {
        if let Stmt::Assign(_, value) = stmt {
            *value = Rvalue::Abstract(Box::new([]));
            broken += 1;
        }
    }
    assert!(broken > 1, "the body assigns more than once");
    let before = db.reported().len();
    let mut g = Gen::new(&mut db, package, "app".to_string());
    let id = g.function(instance);
    emit::write_body(&mut g, id, instance, Rc::new(body));
    // The placeholder: one instruction that stops, and no registers.
    let function = &g.module.functions[usize::from(id)];
    assert_eq!(function.nreg, 0);
    assert_eq!(g.module.instructions.last().copied(), Some(hex_vm::unreachable()));
    let internal: Vec<&'static str> = db.reported()[before..]
        .iter()
        .filter_map(|diagnostic| match diagnostic.kind {
            DiagnosticKind::Internal { what, .. } => Some(what),
            _ => None,
        })
        .collect();
    assert_eq!(internal, ["compiled code holds a value only an instance knows"]);
}
