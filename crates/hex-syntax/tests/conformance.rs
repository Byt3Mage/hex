//! The conformance suite of the front end: every code sample of the language
//! definition must lex and parse without an error.
//!
//! `conformance/` holds the definition and the core library's as they are, in
//! Markdown, and the samples are read out of them, so a sample here is never
//! an old one. To change them, export both documents again.
//!
//! A sample is a file, the body of a function, or lines that are each a
//! signature or an expression. Which one is not written down, so a sample
//! passes when it reads as any of them (`forms`). Chapters 2 and 3 show the
//! grammar rather than programs, and are left out.
//!
//! What the parser must reject, and the shape of what it accepts, is checked
//! by its unit tests, which name their rules in `// rule: <id>` comments.

use std::path::Path;

use hex_syntax::{lexer::tokenize, parser::parse, symbol::Interner};

mod samples;

use samples::{Sample, forms, samples};

/// Every error in `src`, as `line:column message`.
fn errors(src: &str) -> Vec<String> {
    let place = |offset: u32| {
        let before = &src.as_bytes()[..(offset as usize)];
        let line = before.iter().filter(|&&byte| byte == b'\n').count() + 1;
        let start = before.iter().rposition(|&byte| byte == b'\n').map_or(0, |at| at + 1);
        format!("{line}:{}", before.len() - start + 1)
    };
    let mut interner = Interner::new();
    let lexed = tokenize(src, &mut interner).expect("a sample is small");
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
    let mut failures = Vec::new();
    for file in ["definition.md", "core.md"] {
        let document = std::fs::read_to_string(dir.join(file)).expect("a readable document");
        let samples = samples(&document);
        assert!(!samples.is_empty(), "{file} holds no samples");
        for Sample { line, section, text } in samples {
            let errors = forms(&text).map(|form| errors(&form));
            if errors.iter().all(|errors| !errors.is_empty()) {
                let fewest = errors.iter().min_by_key(|errors| errors.len()).expect("three forms");
                failures.push(format!("{file}:{line} ({section}): {}\n{text}", fewest.join("\n")));
            }
        }
    }
    assert!(failures.is_empty(), "{} fail\n{}", failures.len(), failures.join("\n"));
}
