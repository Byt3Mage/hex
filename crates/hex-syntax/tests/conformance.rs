//! The conformance suite of the front end: the code samples of the language
//! definition, each of which must lex and parse without an error.
//!
//! The samples of chapter `NN` are the cases of `conformance/NN-name.hxl`,
//! named after their sections. A case is the sample's text under a header:
//!
//! ```text
//! //# case: 9.14 Closures
//! //# as: statements
//! f := |x: f32| x * scale;
//! ```
//!
//! What a sample is, after `//# as:`:
//!
//! - `items`: a file.
//! - `statements`: the body of a function.
//! - `signatures`: functions without bodies, one a line, and without the `;`
//!   that ends one in a file.
//!
//! A sample is written as the definition has it, but for three changes that
//! make it a program: a body the definition leaves out as `{ … }` is empty,
//! an expression shown on a line of its own ends in `;`, and the samples that
//! show grammar or Rust are not here.
//!
//! What the parser must reject, and the shape of what it accepts, is checked
//! by its unit tests, which name their rules in `// rule: <id>` comments.

use std::path::Path;

use hex_syntax::{lexer::tokenize, parser::parse, span::LineIndex, symbol::Interner};

/// One sample.
struct Case {
    /// The file it is in and its name, for messages.
    place: String,
    form: String,
    text: String,
}

/// The cases of `source`, the contents of the file named `file`.
fn cases(file: &str, source: &str) -> Vec<Case> {
    let mut cases: Vec<Case> = Vec::new();
    for line in source.lines() {
        if let Some(name) = line.strip_prefix("//# case: ") {
            cases.push(Case {
                place: format!("{file}: case `{name}`"),
                form: String::new(),
                text: String::new(),
            });
            continue;
        }
        let case = cases
            .last_mut()
            .unwrap_or_else(|| panic!("{file}: text before the first case"));
        match line.strip_prefix("//# as: ") {
            Some(form) => case.form = form.to_string(),
            None => {
                case.text.push_str(line);
                case.text.push('\n');
            }
        }
    }
    cases
}

/// The file a case stands for.
fn program(case: &Case) -> String {
    match case.form.as_str() {
        "items" => case.text.clone(),
        "statements" => format!("fn sample() {{\n{}}}\n", case.text),
        "signatures" => case
            .text
            .lines()
            .filter(|line| !line.is_empty())
            .map(|line| format!("{line};\n"))
            .collect(),
        form => panic!("{}: unknown form `{form}`", case.place),
    }
}

/// Every error in `src`, as `line:column message`.
fn errors(src: &str) -> Vec<String> {
    let lines = LineIndex::new(src);
    let place = |offset: u32| {
        let at = lines.line_col(offset);
        format!("{}:{}", at.line, at.column)
    };
    let mut interner = Interner::new();
    let lexed = tokenize(src).expect("a sample is small");
    let mut errors: Vec<String> = lexed
        .errors
        .iter()
        .map(|error| format!("{} {error}", place(error.span.start)))
        .collect();
    let parsed = parse(src, lexed, &mut interner);
    errors.extend(
        parsed
            .errors
            .iter()
            .map(|error| format!("{} {error}", place(error.span.start))),
    );
    errors
}

#[test]
fn every_sample_of_the_definition_parses() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("conformance");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .expect("the suite's directory")
        .map(|entry| entry.expect("a readable entry").path())
        .collect();
    files.sort();
    let mut failures = Vec::new();
    let mut count = 0;
    for path in &files {
        let file = path.file_name().expect("a file name").to_string_lossy();
        let source = std::fs::read_to_string(path).expect("a readable case file");
        for case in cases(&file, &source) {
            count += 1;
            let src = program(&case);
            for error in errors(&src) {
                failures.push(format!("{}: {error}\n{src}", case.place));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert_eq!(count, 38, "the definition has 38 samples of Hexlang");
}
