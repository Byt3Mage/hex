//! Errors, warnings, and notes as the terminal shows them: what is wrong, where,
//! and the line of the source.

use std::fmt::Write;

use hex_compiler::{
    db::Db,
    diagnostics::{Diagnostic, Severity},
    source::FileId,
};

use crate::{Failure, load::Loaded};

/// Checks every package of the program. The warnings and the notes are given, and
/// where there is an error, all of it is the failure.
pub fn checked(loaded: &mut Loaded) -> Result<String, Failure> {
    let found = loaded.db.all_diagnostics(&loaded.all);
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

/// What the assembler says of instructions in the program, when `output`, which is from the C
/// compiler, says something of a file of it: `game.hxl:3: Error: no such instruction`, or with
/// a column after the line.
pub fn of_assembler(db: &Db, output: &str) -> Option<String> {
    let mut found: Vec<(FileId, usize, &str)> = Vec::new();
    for line in output.lines() {
        for file in db.sources.ids() {
            let path = db.sources.get(file).path.display().to_string();
            let Some(rest) = line.strip_prefix(&path).and_then(|rest| rest.strip_prefix(':')) else { continue };
            let Some((number, rest)) = rest.split_once(':') else { continue };
            let Ok(number) = number.parse() else { continue };
            // gcc says no column.
            let said = match rest.split_once(':') {
                Some((column, rest)) if column.parse::<usize>().is_ok() => rest,
                _ => rest,
            };
            let said = said.trim_start();
            let said = said.strip_prefix("error: ").or_else(|| said.strip_prefix("Error: "));
            // Each copy that C makes of a block has the same mistakes.
            if let Some(said) = said
                && !found.contains(&(file, number, said))
            {
                found.push((file, number, said));
            }
        }
    }
    let mut out = String::new();
    for &(file, number, said) in &found {
        let source = db.sources.get(file);
        let line = source.text.lines().nth(number - 1).unwrap_or_default();
        let code = line.trim();
        let before = &line[..line.len() - line.trim_start().len()];
        let margin = " ".repeat(number.to_string().len());
        let _ = writeln!(
            out,
            "error: the assembler says: {said}\n{margin}--> {}:{number}\n{margin} |\n{number} | {line}\n{margin} | {before}{}\n",
            source.path.display(),
            "^".repeat(code.chars().count().max(1))
        );
    }
    let count = found.len();
    let _ = write!(out, "{count} {}", if count == 1 { "error" } else { "errors" });
    (count > 0).then_some(out)
}
