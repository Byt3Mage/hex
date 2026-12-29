//! The files of a package after its macros ran, as `hexc expand` prints them. A call that
//! failed is as it was written.

use std::path::PathBuf;

use hex_syntax::{
    ast::{Ast, ExprId, ExprKind, FieldInit, FieldPat, Ident, PatKind},
    fx::{HashMap, HashSet},
    index::Idx,
    span::Span,
    symbol::Symbol,
    tt,
};

use super::{Db, Mark, Piece, code::Made};
use crate::{
    resolve::{DefId, LocalId, PackageId, PatRes, Res},
    source::FileId,
};

impl Db {
    /// Each file of `package` in which macros gave something, as it is then.
    pub fn expanded_files(&mut self, package: PackageId) -> Vec<(PathBuf, String)> {
        let items = self.package_items(package);
        let made = items.files.iter().filter(|&&file| self.macros.made(file).is_some());
        let made: Vec<FileId> = made.copied().collect();
        let mut out = Vec::with_capacity(made.len());
        for file in made {
            let source = self.sources.get(file);
            let (path, end) = (source.path.clone(), source.text.len() as u32);
            out.push((path, self.printed(package, file, Span::new(0, end))));
        }
        out
    }

    /// The declaration that `path` names in `package`, with what was made for it by the calls
    /// above it. `None` when there is none.
    pub fn expanded_item(&mut self, package: PackageId, path: &str) -> Option<String> {
        let items = self.package_items(package);
        let mut names = path.split("::").peekable();
        let root = self.def(items.root).name.map(|name| self.text(name.name).to_string());
        names.next_if(|&name| Some(name) == root.as_deref());
        let mut found = items.root;
        for name in names {
            let name = self.interner.get(name)?;
            let scope = *self.module_scopes.get(&found)?;
            found = self.scope(scope).names.get(&name)?.def;
        }
        let own = *self.def(found);
        let parsed = self.file_ast(own.file);
        let item = &parsed.ast[own.item?];
        let docs = parsed.ast.list(item.docs).first();
        let mut span = docs.map_or(item.span, |docs| docs.to(item.span));
        if let Some(made) = self.macros.made(own.file) {
            let text = &self.sources.get(own.file).text;
            // What the calls above it gave is right after it.
            let after = |span: &Span| {
                let mut results = made.results.iter();
                let is_next = |own: &&Span| {
                    (own.start >= span.end) && text[span.end as usize..own.start as usize].trim().is_empty()
                };
                results.find(is_next).copied()
            };
            while let Some(next) = after(&span).filter(|next| !next.is_empty()) {
                span = span.to(next);
            }
        }
        Some(self.printed(own.package, own.file, span))
    }

    /// The text at `span` of `file`, where no two variables that a function has look the same
    /// unless the program itself names them so, and with the parentheses that a group needs.
    fn printed(&mut self, package: PackageId, file: FileId, span: Span) -> String {
        let mut edits: Vec<(Span, String)> = Vec::new();
        self.renamed(package, file, &mut edits);
        if let Some(made) = self.macros.made(file).cloned() {
            for &(at, file, call) in &made.failed {
                edits.push((Span::new(at, at), self.source_text(file, call)));
            }
            grouped(&self.file_ast(file).ast, &made, &mut edits);
        }
        edits.retain(|(own, _)| (span.start <= own.start) && (own.end <= span.end));
        // Where two are at one place, an opening one is before a closing one of nothing.
        edits.sort_by_key(|(own, _)| (own.start, own.end));
        let text = &self.sources.get(file).text;
        let mut out = String::with_capacity(span.len() as usize);
        let mut from = span.start;
        for (own, new) in &edits {
            out.push_str(&text[(from as usize)..(own.start as usize)]);
            out.push_str(new);
            from = own.end;
        }
        out.push_str(&text[(from as usize)..(span.end as usize)]);
        out
    }

    /// Adds a new name for each variable of a macro that looks like another one of the same
    /// function.
    fn renamed(&mut self, package: PackageId, file: FileId, edits: &mut Vec<(Span, String)>) {
        let parsed = self.file_ast(file);
        let ast = &parsed.ast;
        let short = shorthands(ast);
        let items = self.package_items(package);
        let defs: Vec<DefId> = items
            .defs
            .iter()
            .copied()
            .filter(|&def| self.def(def).file == file)
            .collect();
        let idents = self.lexed(file);
        let idents: HashSet<String> = idents
            .tokens
            .iter()
            .filter(|token| token.kind == tt![ident])
            .map(|token| self.source_text(file, token.span))
            .collect();
        for def in defs {
            let resolution = self.resolution(def);
            let mut named: HashMap<Symbol, Vec<(LocalId, Mark)>> = HashMap::default();
            for (index, local) in resolution.locals.iter().enumerate() {
                let mark = self.mark_at(file, local.name.span.start);
                named
                    .entry(local.name.name)
                    .or_default()
                    .push((LocalId::new(index), mark));
            }
            let mut new: HashMap<LocalId, String> = HashMap::default();
            let mut named: Vec<(Symbol, Vec<(LocalId, Mark)>)> = named.into_iter().collect();
            named.sort_by_key(|(_, locals)| locals[0].0);
            for (name, locals) in named {
                // The first keeps it, or those of the program.
                let first = locals.iter().map(|&(_, mark)| mark).find(|&mark| mark == Mark::NONE);
                let first = first.unwrap_or(locals[0].1);
                let name = self.text(name);
                let mut numbered = (1..).map(|number| format!("{name}_{number}"));
                let mut unused = || numbered.find(|new| !idents.contains(new)).unwrap_or_default();
                let mut names: HashMap<Mark, String> = HashMap::default();
                for (local, mark) in locals.into_iter().filter(|&(_, mark)| mark != first) {
                    let name = names.entry(mark).or_insert_with(&mut unused);
                    new.insert(local, name.clone());
                }
            }
            if new.is_empty() {
                continue;
            }
            let mut rename = |name: Ident, local: LocalId| {
                let Some(new) = new.get(&local) else { return };
                let is_short = short.contains(&name.span.start);
                let new = if is_short { format!("{}: {new}", self.text(name.name)) } else { new.clone() };
                edits.push((name.span, new));
            };
            for (pat, res) in resolution.pats.iter() {
                let name = match ast[pat].kind {
                    PatKind::Bind { name, .. } | PatKind::Comptime(name) => name,
                    PatKind::Rest { name: Some(name), .. } => name,
                    _ => continue,
                };
                if let &PatRes::Binding(local) = res {
                    rename(name, local);
                }
            }
            for (expr, res) in resolution.names.iter() {
                if let (ExprKind::Name(name), &Res::Local(local)) = (ast[expr].kind, res) {
                    rename(name, local);
                }
            }
        }
    }
}

/// Where each name is that stands for a field and for a variable at once.
fn shorthands(ast: &Ast) -> HashSet<u32> {
    let mut found = HashSet::default();
    for expr in &ast.exprs {
        let ExprKind::StructLit { fields, .. } = expr.kind else { continue };
        for field in ast.list(fields) {
            if let &FieldInit::Named { name, value } = field
                && (ast[value].span == name.span)
            {
                found.insert(name.span.start);
            }
        }
    }
    for pat in &ast.pats {
        let PatKind::Struct { fields, .. } = pat.kind else { continue };
        for field in ast.list(fields) {
            if let &FieldPat::Named { name, pat } = field
                && (ast[pat].span == name.span)
            {
                found.insert(name.span.start);
            }
        }
    }
    found
}

/// Adds parentheses around each group that is in an operator, or that an operator or a `.` is
/// after, and that would fall apart without them.
fn grouped(ast: &Ast, made: &Made, edits: &mut Vec<(Span, String)>) {
    let groups: HashSet<Span> = made.group_spans().collect();
    if groups.is_empty() {
        return;
    }
    let mut done: HashSet<Span> = HashSet::default();
    for index in 0..ast.exprs.len() {
        let expr = ExprId::from_index(index);
        let mut parts: Vec<ExprId> = Vec::new();
        match ast[expr].kind {
            ExprKind::Binary { lhs, rhs, .. }
            | ExprKind::Is { lhs, rhs }
            | ExprKind::Result { ok: lhs, error: rhs } => {
                parts.extend([lhs, rhs]);
            }
            ExprKind::Cast { expr, .. } => parts.push(expr),
            ExprKind::Unary { operand, .. } | ExprKind::Ref { operand, .. } => parts.push(operand),
            ExprKind::Field { base, .. } | ExprKind::OptField { base, .. } | ExprKind::Index { base, .. } => {
                parts.push(base);
            }
            ExprKind::Call { callee, .. } => parts.push(callee),
            ExprKind::Range { start, end, .. } => parts.extend([start, end].into_iter().flatten()),
            ExprKind::Catch { lhs, .. } => parts.push(lhs),
            _ => {}
        }
        for part in parts {
            let own = &ast[part];
            let is_loose = matches!(
                own.kind,
                ExprKind::Binary { .. }
                    | ExprKind::Is { .. }
                    | ExprKind::Cast { .. }
                    | ExprKind::Unary { .. }
                    | ExprKind::Ref { .. }
                    | ExprKind::Range { .. }
                    | ExprKind::Catch { .. }
                    | ExprKind::Closure { .. }
                    | ExprKind::If { .. }
                    | ExprKind::Match { .. }
            );
            if is_loose && groups.contains(&own.span) && done.insert(own.span) {
                edits.push((Span::new(own.span.start, own.span.start), "(".to_string()));
                edits.push((Span::new(own.span.end, own.span.end), ")".to_string()));
            }
        }
    }
}

/// Whether a list has any token.
pub(crate) fn has_tokens(pieces: &[Piece]) -> bool {
    pieces.iter().any(|piece| matches!(piece, Piece::Token(_)))
}
