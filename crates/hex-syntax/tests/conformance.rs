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

use hex_syntax::{lexer::tokenize, parser::parse, span::LineIndex, symbol::Interner};

/// One sample.
struct Sample {
    /// The line it starts at, and the section it is in.
    line: usize,
    section: String,
    text: String,
}

/// The samples of `document`: what stands between a pair of ``` fences, which
/// are indented in a list, as the text between them is.
fn samples(document: &str) -> Vec<Sample> {
    let mut samples = Vec::new();
    let mut section = "";
    let mut lines = document.lines().enumerate();
    while let Some((number, line)) = lines.next() {
        if line.starts_with('#') {
            section = line.trim_start_matches(['#', ' ']);
        }
        let indent = line.len() - line.trim_start().len();
        if !line.trim_start().starts_with("```") {
            continue;
        }
        let mut text = String::new();
        for (_, line) in lines.by_ref().take_while(|(_, line)| line.trim() != "```") {
            text.push_str(line.get(indent..).unwrap_or(""));
            text.push('\n');
        }
        if !section.starts_with("2.") && !section.starts_with("3.") {
            samples.push(Sample {
                line: number + 1,
                section: section.to_string(),
                text,
            });
        }
    }
    samples
}

/// The programs a sample may stand for. What it leaves out as `{ … }` is empty,
/// and any other `…` is a name.
fn forms(text: &str) -> [String; 3] {
    let text = text.replace("{ … }", "{}").replace('…', "x");
    // A line that ends like an expression or a signature, before any comment,
    // ends in a `;`.
    let mut ended = String::new();
    for line in text.lines() {
        let (code, comment) = line.split_at(line.find("//").unwrap_or(line.len()));
        let code = code.trim_end();
        let whole = code.ends_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | ')' | ']' | '}' | '>' | '!'));
        ended.push_str(code);
        ended.push_str(if whole { "; " } else { " " });
        ended.push_str(comment);
        ended.push('\n');
    }
    let body = |text: &str| format!("fn sample() {{\n{text}\n}}\n");
    [text.clone(), body(&text), body(&ended)]
}

/// Every error in `src`, as `line:column message`.
fn errors(src: &str) -> Vec<String> {
    let lines = LineIndex::new(src);
    let place = |offset: u32| {
        let at = lines.line_col(offset);
        format!("{}:{}", at.line, at.column)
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
