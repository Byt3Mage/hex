//! Errors, warnings, and notes as the terminal shows them: what is wrong, where,
//! and the line of the source.

use std::fmt::Write;

use hex_compiler::{
    db::Db,
    diagnostics::{Diagnostic, Severity},
};

use crate::{Failure, load::Loaded};

/// Checks every package of the program. The warnings and the notes are given, and
/// where there is an error, all of it is the failure.
pub fn checked(loaded: &mut Loaded) -> Result<String, Failure> {
    let mut found = Vec::new();
    for &package in &loaded.all {
        // One in the files of a package may be found by another that uses it.
        let mut own = loaded.db.diagnostics(package);
        own.retain(|own| !found.contains(own));
        found.append(&mut own);
    }
    let errors = found.iter().filter(|own| own.severity() == Severity::Error).count();
    let mut out = shown(&loaded.db, &found);
    if errors == 0 {
        return Ok(out);
    }
    let _ = write!(out, "{errors} {}", if errors == 1 { "error" } else { "errors" });
    Err(Failure::Program(out))
}

/// Each of `found`, as
///
/// ```text
/// error: expected `i32`, and this is `bool`
///  --> game.hxl:3:14
///   |
/// 3 |     x: i32 = true;
///   |              ^^^^
/// ```
pub fn shown(db: &Db, found: &[Diagnostic]) -> String {
    let mut out = String::new();
    for own in found {
        let source = db.sources.get(own.file);
        let start = own.span.start as usize;
        let from = source.text[..start].rfind('\n').map_or(0, |at| at + 1);
        let line = source.text[from..].lines().next().unwrap_or_default();
        let column = source.text[from..start].chars().count();
        // What is wrong may go on for many lines. The first shows where.
        let end = (own.span.end as usize).min(from + line.len()).max(start);
        let width = source.text[start..end].chars().count().max(1);
        let number = source.line(own.span.start);
        let margin = " ".repeat(number.to_string().len());
        let what = match own.severity() {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        };
        // A tab before it stays one, so that the marks are under it.
        let before: String = line
            .chars()
            .take(column)
            .map(|c| if c == '\t' { '\t' } else { ' ' })
            .collect();
        let _ = writeln!(
            out,
            "{what}: {}\n{margin}--> {}:{number}:{}\n{margin} |\n{number} | {line}\n{margin} | {before}{}\n",
            own.kind,
            source.path.display(),
            column + 1,
            "^".repeat(width)
        );
    }
    out
}
