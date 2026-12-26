//! The code samples of the language definition and the core library, read out
//! of the documents. The tests of every stage of the front end use them.

/// One sample.
pub struct Sample {
    /// The line it starts at, and the section it is in.
    pub line: usize,
    pub section: String,
    pub text: String,
}

/// The samples of `document`: what stands between a pair of ``` fences, which
/// are indented in a list, as the text between them is.
pub fn samples(document: &str) -> Vec<Sample> {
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
pub fn forms(text: &str) -> [String; 3] {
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
