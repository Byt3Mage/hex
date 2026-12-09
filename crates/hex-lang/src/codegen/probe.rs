//! Code generation of one body handed in, rather than read from the
//! database, for `hex-fuzz`, which hands in bodies it has changed. Only
//! with the `fuzz` feature.

use std::rc::Rc;

use super::{Gen, emit};
use crate::{db::Db, diagnostics::Diagnostic, mir::Body, mir::instance::InstanceId, resolve::PackageId};

/// Writes `body` as the code of `instance`, compiled in `package`, and
/// gives what that reported: the internal errors kept with the database
/// and the code generation problems found, such as a function past the
/// register file. The code itself is dropped.
pub fn write_body(db: &mut Db, package: PackageId, instance: InstanceId, body: Body) -> Vec<Diagnostic> {
    let before = db.reported().len();
    let mut g = Gen::new(db, package, "probe".to_string());
    let id = g.function(instance);
    emit::write_body(&mut g, id, instance, Rc::new(body));
    let mut reported = std::mem::take(&mut g.diagnostics);
    drop(g);
    reported.extend(db.reported().get(before..).unwrap_or_default().iter().cloned());
    reported
}
