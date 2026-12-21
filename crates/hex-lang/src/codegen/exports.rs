//! A package's exports: the functions another package can reach and call
//! through the package's module (section 12.2 of the language
//! definition). A function is exported when it is not generic, has a body,
//! runs at run time (spec 5.6.5), and can be named from outside through
//! `pub` names starting at the package's root, re-exports included. It is exported under the path it
//! is reached by, such as `step` or `physics::step`: the shortest path,
//! and the first in alphabetical order among equally short ones.

use crate::fx::HashSet;

use crate::{
    db::Db,
    resolve::{DefId, DefKind, PackageId},
    sema::items,
    syntax::ast::Visibility,
};

/// The exports of `package`, each with its name, in the order they are
/// found: shorter paths first, alphabetically within a module.
pub fn exports(db: &mut Db, package: PackageId) -> Vec<(DefId, String)> {
    let map = db.def_map(package);
    let root = db.package_items(package).root;
    let mut found: Vec<(DefId, String)> = Vec::new();
    let mut named: HashSet<DefId> = HashSet::default();
    // Modules to visit, breadth first, each with the path that reaches it.
    let mut modules: Vec<(DefId, String)> = vec![(root, String::new())];
    let mut visited = vec![root];
    let mut next = 0;
    while next < modules.len() {
        let (module, prefix) = modules[next].clone();
        next += 1;
        let mut names: Vec<_> = map.modules[&module]
            .names
            .iter()
            .filter(|(_, binding)| binding.vis == Visibility::Pub)
            .map(|(&name, binding)| (db.name(name).to_string(), binding.def))
            .collect();
        names.sort();
        for (name, def) in names {
            // Only this package's own definitions are its exports.
            if db.def(def).package != package {
                continue;
            }
            let path = format!("{prefix}{name}");
            let kind = db.def(def).kind;
            match kind {
                DefKind::Module if !visited.contains(&def) => {
                    visited.push(def);
                    modules.push((def, format!("{path}::")));
                }
                DefKind::Fn if !named.contains(&def) && callable(db, def) => {
                    named.insert(def);
                    found.push((def, path));
                }
                _ => {}
            }
        }
    }
    found
}

/// Whether the function `def` can be an export: it has a body and no
/// generic parameters, its own or its parent's.
fn callable(db: &mut Db, def: DefId) -> bool {
    let sig = db.fn_sig(def);
    !sig.attrs.body_supplied && items::identity_args(db, def).is_empty() && !items::runs_at_compile_time(db, def)
}
