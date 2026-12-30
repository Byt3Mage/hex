//! Runs the macros of a package, and puts what they give where they are called
//! (spec 7.10.16).
//!
//! It goes in rounds. A **version** of the package is set up as its files are then, and each
//! call in them that is in no other call is run there, as the value of a constant that calls
//! the macro. What it gives takes the place of the call, which makes a file anew. The calls
//! in what was given are run in the next round, with a new version, and so on until none is
//! left.
//!
//! The code of a macro of the package itself may have calls in it, so a macro may have to
//! wait for a later round. When a round gets nowhere, those left need each other, or have an
//! error, which is only shown then.
//!
//! A version is a package of its own, whose definitions nothing else sees. Only what macros
//! run is checked in one.

use std::path::Path;

use hex_syntax::{
    ast::{Ast, ExprId, ExprKind, Ident, ItemKind, Lit, MacroCall, Stands},
    fx::HashMap,
    parser::{self, Holds},
    span::Span,
    symbol::Symbol,
    token::TokenKind,
    tt,
};

use super::{
    Db, Mark, Piece, Place, Running, Token, Written,
    code::{Gap, Section},
};
use crate::{
    attributes,
    diagnostics::{Diagnostic, DiagnosticKind, Severity},
    eval::Spot,
    resolve::{self, Def, DefId, DefKind, PackageId, PathRoot, ResolveErrorKind, ScopeId, Vis},
    source::FileId,
    types::ty::{Arg, TyId, TyKind},
};

/// How many rounds there are at most, which is how deep calls in what calls give may go.
const ROUNDS: usize = 64;

/// What became of a call.
enum Outcome {
    /// It gave the list of this number.
    Gave(u32),
    /// It has an error of its own.
    Failed,
    /// Something that it needs may be there in the next round. Until then, these are wrong.
    Waits(Vec<Diagnostic>),
}

/// A call that is to be run, and where it is.
#[derive(Clone, Copy)]
struct Call {
    file: FileId,
    call: ExprId,
    stands: Stands,
    span: Span,
}

/// A parameter of a macro, by where its value comes from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum From {
    /// An argument, as code
    Code,
    Text,
    Source,
    Item,
    /// An argument, as a value
    Value,
}

/// A parameter of a macro.
#[derive(Clone, Copy)]
struct Param {
    from: From,
    /// Whether a call may leave it out: a `?Tokens` or a `?Text` (spec 7.10.20).
    is_optional: bool,
}

/// Whether `ty` is the type `name` of `core::macros`.
fn is_macro_type(db: &mut Db, ty: TyId, name: &str) -> bool {
    let TyKind::Named { def, .. } = db.types.kind(ty) else { return false };
    db.core_path(&["macros", name]) == Some(def)
}

impl Db {
    /// Runs the macros of `package`, whose dependencies are done, and keeps the files that
    /// it has then.
    pub(crate) fn expand(&mut self, package: PackageId) {
        let written = resolve::module_files(self, package);
        let mut files: HashMap<FileId, FileId> = HashMap::default();
        let mut has_error = false;
        for round in 0.. {
            let mut calls = Vec::new();
            for &file in &written {
                calls.extend(self.calls_of(files.get(&file).copied().unwrap_or(file)));
            }
            if calls.is_empty() {
                break;
            }
            let version = self.add_version(package);
            self.macros.expanded.insert(version, files.clone());
            self.set_version(Some(version));
            self.package_items(version);
            let mut outcomes = Vec::with_capacity(calls.len());
            // What is said of each call
            let mut said: Vec<Vec<Diagnostic>> = Vec::with_capacity(calls.len());
            for &call in &calls {
                let before = self.late_count();
                let outcome = match round < ROUNDS {
                    true => self.run_macro(version, call),
                    false => {
                        let name = self.call_name(call);
                        self.call_error(call.file, call.span, ResolveErrorKind::MacroDepth { name });
                        Outcome::Failed
                    }
                };
                said.push(self.take_late(before));
                outcomes.push(outcome);
            }
            // What waits for nothing any more has an error.
            if outcomes.iter().all(|outcome| matches!(outcome, Outcome::Waits(_))) {
                for ((outcome, said), &call) in outcomes.iter_mut().zip(&mut said).zip(&calls) {
                    let Outcome::Waits(found) = std::mem::replace(outcome, Outcome::Failed) else { continue };
                    let is_error = |own: &Diagnostic| own.severity() == Severity::Error;
                    // What is wrong with a macro is only said once.
                    if !found.iter().any(is_error) && !has_error {
                        let name = self.call_name(call);
                        let kind = ResolveErrorKind::MacroFailed { name };
                        said.push(resolve::error(call.file, call.span, kind));
                    }
                    said.extend(found);
                    has_error = true;
                }
            }
            has_error |= said.iter().flatten().any(|own| own.severity() == Severity::Error);
            self.set_version(None);
            for &file in &written {
                let now = files.get(&file).copied().unwrap_or(file);
                let mut own = Vec::new();
                let mut errors = Vec::new();
                for ((&call, outcome), said) in calls.iter().zip(&outcomes).zip(&mut said) {
                    if (call.file == now) && !matches!(outcome, Outcome::Waits(_)) {
                        own.push((call, outcome));
                        errors.append(said);
                    }
                }
                if let Some(made) = self.splice(package, now, &own, errors) {
                    files.insert(file, made);
                }
            }
        }
        if has_error {
            // What was not found is said already.
            self.macros.missed.borrow_mut().clear();
        }
        self.macros.expanded.insert(package, files);
    }

    /// Changes which package's macros run, and with it which impls there are.
    fn set_version(&mut self, version: Option<PackageId>) {
        self.macros.version = version;
        self.forget_impls();
    }

    /// The file that stands for `file` in `package`.
    pub(crate) fn expanded(&self, package: PackageId, file: FileId) -> FileId {
        let files = self.macros.expanded.get(&package);
        files.and_then(|files| files.get(&file)).copied().unwrap_or(file)
    }

    /// Reports each name that the code of a macro of `package` found elsewhere, and that a
    /// macro then declared nearer to it (spec 7.10.17).
    pub(crate) fn check_missed(&mut self, package: PackageId) -> Vec<Diagnostic> {
        let missed: Vec<(DefId, Symbol)> = self.macros.missed.borrow_mut().drain().collect();
        let mut found = Vec::new();
        for (module, name) in missed {
            if self.written_package(self.def(module).package) != package {
                continue;
            }
            let module = self.same_module(module, package);
            let Some(binding) = self.module_scope(module).names.get(&name) else { continue };
            let own = *self.def(binding.def);
            let Some(ident) = own.name.filter(|_| own.package == package) else { continue };
            let Some(made) = self.macros.made(own.file) else { continue };
            let is_given = |own: &Span| (own.start <= ident.span.start) && (ident.span.end <= own.end);
            if made.results.iter().any(is_given) {
                let name = self.text(name).to_string();
                let kind = ResolveErrorKind::MeantOther { name };
                found.push(resolve::error(own.file, ident.span, kind));
            }
        }
        found
    }

    // ---------------------------------------------------------------------
    // Calls

    /// The calls of macros in `file` that are in no other.
    fn calls_of(&mut self, file: FileId) -> Vec<Call> {
        let parsed = self.file_ast(file);
        let ast = &parsed.ast;
        let is_macro = |own: &&MacroCall| match ast[own.call].kind {
            ExprKind::Builtin { name, .. } => !self.builtins.contains_key(&name.name),
            _ => true,
        };
        let mut calls: Vec<Call> = ast
            .calls
            .iter()
            .filter(is_macro)
            .map(|&MacroCall { call, stands }| Call { file, call, stands, span: ast[call].span })
            .collect();
        calls.sort_by_key(|call| (call.span.start, std::cmp::Reverse(call.span.end)));
        let mut end = 0;
        calls.retain(|call| {
            let is_outer = call.span.start >= end;
            end = end.max(call.span.end);
            is_outer
        });
        calls
    }

    fn call_parts(ast: &Ast, call: ExprId) -> (Vec<Ident>, Vec<ExprId>, Option<Span>) {
        match ast[call].kind {
            ExprKind::Builtin { name, args } => (vec![name], ast.list(args).to_vec(), None),
            ExprKind::Macro { path, args, source } => (ast.list(path).to_vec(), ast.list(args).to_vec(), source),
            _ => (Vec::new(), Vec::new(), None),
        }
    }

    /// The path that `call` names its macro by.
    fn call_name(&mut self, call: Call) -> String {
        let parsed = self.file_ast(call.file);
        let (path, ..) = Self::call_parts(&parsed.ast, call.call);
        let names: Vec<&str> = path.iter().map(|name| self.text(name.name)).collect();
        names.join("::")
    }

    fn call_error(&mut self, file: FileId, span: Span, kind: ResolveErrorKind) {
        self.late(resolve::error(file, span, kind));
    }

    /// Where `call` is in the package `version`: the scope that its names are looked up in,
    /// and the module.
    fn call_scope(&mut self, version: PackageId, call: Call) -> (ScopeId, DefId) {
        let items = self.package_items(version);
        if let Some(&known) = items.calls.get(&(call.file, call.call)) {
            return known;
        }
        // One in a pattern, which nothing walks. The module is the innermost around it.
        let parsed = self.file_ast(call.file);
        let mut found = items.root;
        for &def in items.defs.iter().filter(|&&def| self.def(def).kind == DefKind::Module) {
            let own = self.def(def);
            let is_around = match own.item {
                Some(item) => {
                    let span = parsed.ast[item].span;
                    (span.start <= call.span.start) && (call.span.end <= span.end)
                }
                None => true,
            };
            if (own.file == call.file) && is_around {
                found = def;
            }
        }
        (self.module_scopes[&found], found)
    }

    /// The function that `path`, written in `file`, names for code of `module`.
    fn macro_named(
        &mut self,
        path: &[Ident],
        file: FileId,
        (scope, module): (ScopeId, DefId),
    ) -> Result<DefId, (Span, ResolveErrorKind)> {
        let mut found: Option<DefId> = None;
        let text = |db: &Db, name: Ident| db.text(name.name).to_string();
        for &name in path {
            let at = name.span.start;
            let from = self.viewer(file, at, module);
            let next = match (PathRoot::from_text(self.text(name.name)), found) {
                (Some(PathRoot::Package), None) => self.items_root(self.def(from).package),
                (Some(PathRoot::Super), _) => self.def(found.unwrap_or(from)).parent,
                (_, None) => self.outside(self.marked(file, name), scope, module),
                (_, Some(around)) => {
                    let names = self.module_scopes.get(&around).map(|&scope| &self.scope(scope).names);
                    match names.and_then(|names| names.get(&name.name)) {
                        Some(binding) if !self.visible_at(binding.vis, file, at, module) => {
                            return Err((name.span, ResolveErrorKind::Private { name: text(self, name) }));
                        }
                        binding => binding.map(|binding| binding.def),
                    }
                }
            };
            let missing = ResolveErrorKind::UnresolvedMacro { name: text(self, name) };
            found = Some(next.ok_or((name.span, missing))?);
        }
        let last = path[path.len() - 1];
        let name = text(self, last);
        let Some(def) = found.filter(|&def| self.def(def).kind == DefKind::Fn) else {
            return Err((last.span, ResolveErrorKind::UnresolvedMacro { name }));
        };
        if self.is_generated(def) {
            return Err((last.span, ResolveErrorKind::Generated { name }));
        }
        Ok(def)
    }

    /// Runs `call`, which is in the package `version`.
    fn run_macro(&mut self, version: PackageId, call: Call) -> Outcome {
        let around = self.call_scope(version, call);
        let parsed = self.file_ast(call.file);
        let (path, args, source) = Self::call_parts(&parsed.ast, call.call);
        let waits = |span: Span, kind| Outcome::Waits(vec![resolve::error(call.file, span, kind)]);
        let name = self.call_name(call);
        let found = match self.macro_named(&path, call.file, around) {
            Ok(found) => found,
            Err((span, kind)) => return waits(span, kind),
        };
        let signature = self.signature(found);
        if !is_macro_type(self, signature.ret, "Tokens") {
            let errors = resolve_errors(self, found);
            if !errors.is_empty() {
                return Outcome::Waits(errors);
            }
            return waits(path[path.len() - 1].span, ResolveErrorKind::PlainFn { name });
        }
        let kind = match self.def(found).item {
            Some(item) => self.file_ast(self.def(found).file).ast[item].kind,
            None => return waits(call.span, ResolveErrorKind::PlainFn { name }),
        };
        let params: Vec<Param> = attributes::part_tys(self, found, &kind)
            .into_iter()
            .map(|ty| self.param_of(ty))
            .collect();
        if let Err(kind) = self.fits(&name, &params, args.len(), source, call.stands) {
            return waits(call.span, kind);
        }

        // The call becomes the value of a constant.
        let at = self.written(call.file, path[0].span);
        let (file, span) = self.shown_at(call.file, call.span);
        let running = Running {
            name: self.interner.intern(&name),
            at,
            place: Place { file, span },
            module: around.1,
            made: None,
        };
        let mut pieces = self.made_pieces("const made:", at);
        pieces.append(&mut self.core_pieces("Tokens", at));
        pieces.append(&mut self.made_pieces("=", at));
        let last = path[path.len() - 1].span;
        let mut path_pieces = self.pieces_at(call.file, path[0].span.to(last));
        if let Some(Piece::Token(first)) = path_pieces.first_mut() {
            // Without the `@`
            first.kind = tt![ident];
            first.text = Some(path[0].name);
        }
        pieces.append(&mut path_pieces);
        pieces.append(&mut self.made_pieces("(", at));
        let mut args = args.iter();
        for Param { from, .. } in params {
            let (what, list) = match from {
                From::Source => {
                    let pieces = source.map_or_else(Vec::new, |source| self.pieces_at(call.file, source));
                    ("source_of", self.list(pieces))
                }
                From::Item => ("item_of", self.item_above(call)),
                From::Code | From::Text | From::Value => {
                    // What a call leaves out may be.
                    let Some(&arg) = args.next() else {
                        pieces.append(&mut self.made_pieces(".none,", at));
                        continue;
                    };
                    let own = self.pieces_at(call.file, parsed.ast[arg].span);
                    match from {
                        From::Value => {
                            pieces.extend(own);
                            pieces.append(&mut self.made_pieces(",", at));
                            continue;
                        }
                        From::Text if !matches!(parsed.ast[arg].kind, ExprKind::Lit(Lit::Str(_))) => {
                            return waits(parsed.ast[arg].span, ResolveErrorKind::NoText);
                        }
                        From::Text => ("text_from", self.list(own)),
                        _ => ("tokens_of", self.list(own)),
                    }
                }
            };
            pieces.append(&mut self.core_pieces(what, at));
            pieces.append(&mut self.made_pieces(&format!("({list}),"), at));
        }
        pieces.append(&mut self.made_pieces(");", at));

        self.run_pieces(&pieces, version, around, self.def(found).package, running)
    }

    /// The path of the item `name` of `core::macros`, whatever `core` means there.
    fn core_pieces(&mut self, name: &str, at: Written) -> Vec<Piece> {
        let mut pieces = self.made_pieces(&format!("core::macros::{name}"), at);
        if let Some(Piece::Token(root)) = pieces.first_mut() {
            root.text = Some(self.interner.intern(parser::CORE));
        }
        pieces
    }

    /// Runs the constant that `pieces` declare, which calls a macro of the package `of`.
    fn run_pieces(
        &mut self,
        pieces: &[Piece],
        package: PackageId,
        (scope, module): (ScopeId, DefId),
        of: PackageId,
        running: Running,
    ) -> Outcome {
        let made = self.make_piece_file(Path::new("<call>"), pieces);
        let parsed = self.file_ast(made);
        let item = parsed.ast.list(parsed.ast.root).first().copied();
        let Some(ItemKind::Const(decl)) = item.map(|item| parsed.ast[item].kind) else {
            return Outcome::Waits(parsed.diagnostics.clone());
        };
        if !parsed.diagnostics.is_empty() {
            return Outcome::Waits(parsed.diagnostics.clone());
        }
        let def = self.add_def(Def {
            kind: DefKind::Const,
            name: Some(decl.name),
            file: made,
            item,
            parent: Some(module),
            module,
            package,
            vis: Vis::In(module),
            scope,
        });
        self.macros.running.push(Running { made: Some(def), ..running });
        let before = self.late_count();
        let mut wrong = resolve_errors(self, def);
        let is_right = !wrong.iter().any(|own| own.severity() == Severity::Error);
        let value = if is_right { self.const_data(def) } else { None };
        self.macros.running.pop();
        if let Some(data) = value {
            return Outcome::Gave(self.word_at(Spot::from(data)));
        }
        if self.late_error_since(before) {
            return Outcome::Failed;
        }
        // Something that it runs is not right, which is only shown once it stays so.
        for package in [package, of] {
            for &own in &self.package_items(package).defs {
                if self.bodies.done(own).is_some() {
                    wrong.extend(resolve_errors(self, own));
                } else if self.is_resolved(own) {
                    wrong.extend_from_slice(&self.resolution(own).diagnostics);
                }
            }
        }
        Outcome::Waits(wrong)
    }

    /// The call that runs: its `@name`, all of it, and the module it is in.
    pub(crate) fn running_call(&self) -> Option<(Written, (FileId, Span), DefId)> {
        let running = self.macros.running.last()?;
        Some((running.at, (running.place.file, running.place.span), running.module))
    }

    /// The name of the macro whose result `def` is, and where the call is.
    pub(crate) fn call_of(&self, def: DefId) -> Option<(String, FileId, Span)> {
        let running = self.macros.running.iter().find(|own| own.made == Some(def))?;
        let Place { file, span } = running.place;
        Some((format!("`@{}`", self.text(running.name)), file, span))
    }

    /// The declaration that `call` is above, without what is called above it.
    fn item_above(&mut self, call: Call) -> u32 {
        let parsed = self.file_ast(call.file);
        let Stands::Above(item) = call.stands else { return 0 };
        let ast = &parsed.ast;
        let mut above: Vec<Span> = ast
            .calls
            .iter()
            .filter(|own| own.stands == Stands::Above(item))
            .map(|own| ast[own.call].span)
            .collect();
        above.sort_by_key(|span| span.start);
        let docs = ast.list(ast[item].docs).first().copied();
        let whole = docs.map_or(ast[item].span, |docs| docs.to(ast[item].span));
        let mut pieces = Vec::new();
        let mut from = whole.start;
        for span in above {
            pieces.extend(self.pieces_at(call.file, Span::new(from, span.start)));
            from = span.end;
        }
        pieces.extend(self.pieces_at(call.file, Span::new(from, whole.end)));
        self.list(pieces)
    }

    /// The parameter of a macro that has the type `ty`.
    fn param_of(&mut self, ty: Option<TyId>) -> Param {
        let from = self.source_of(ty);
        if from == From::Value
            && let Some(TyKind::Named { def, args }) = ty.map(|ty| self.types.kind(ty))
            && (self.core_name(def) == Some("Option"))
            && let Some(&Arg::Ty(of)) = self.types.list(args).first()
            && let own @ (From::Code | From::Text) = self.source_of(Some(of))
        {
            return Param { from: own, is_optional: true };
        }
        Param { from, is_optional: false }
    }

    /// Where the value of a parameter of the type `ty` comes from.
    fn source_of(&mut self, ty: Option<TyId>) -> From {
        let Some(ty) = ty else { return From::Value };
        let kinds = [
            ("Tokens", From::Code),
            ("Text", From::Text),
            ("Source", From::Source),
            ("Item", From::Item),
        ];
        let found = kinds.into_iter().find(|(name, _)| is_macro_type(self, ty, name));
        found.map_or(From::Value, |(_, from)| from)
    }

    /// Checks that a call gives what the parameters `params` of the macro `name` are.
    fn fits(
        &mut self,
        name: &str,
        params: &[Param],
        args: usize,
        source: Option<Span>,
        stands: Stands,
    ) -> Result<(), ResolveErrorKind> {
        let name = name.to_string();
        let count = |from: From| params.iter().filter(|own| own.from == from).count();
        let (sources, items) = (count(From::Source), count(From::Item));
        if (sources > 1) || (items > 1) {
            let what = if sources > 1 { "Source" } else { "Item" };
            return Err(ResolveErrorKind::MacroTakesTwo { name, what });
        }
        let given = params
            .iter()
            .filter(|own| !matches!(own.from, From::Source | From::Item));
        let needs: Vec<bool> = given.map(|own| !own.is_optional).collect();
        let least = needs.iter().filter(|&&needed| needed).count();
        if needs[..least].contains(&false) {
            return Err(ResolveErrorKind::MacroOptional { name });
        }
        let is_above = matches!(stands, Stands::Above(_));
        let most = needs.len();
        Err(match () {
            () if (sources == 1) && source.is_none() => ResolveErrorKind::NeedsSource { name },
            () if (sources == 0) && source.is_some() => ResolveErrorKind::TakesNoSource { name },
            () if (items == 1) && !is_above => ResolveErrorKind::NeedsItem { name },
            () if (items == 0) && is_above => ResolveErrorKind::TakesNoItem { name },
            () if !(least..=most).contains(&args) => ResolveErrorKind::MacroArgs { name, least, most, given: args },
            () => return Ok(()),
        })
    }

    // ---------------------------------------------------------------------
    // Files

    /// The file `file` of `package` with what its calls gave, or `None` when none gave any.
    /// `errors` are of these calls.
    fn splice(
        &mut self,
        package: PackageId,
        file: FileId,
        calls: &[(Call, &Outcome)],
        mut errors: Vec<Diagnostic>,
    ) -> Option<FileId> {
        let parsed = self.file_ast(file);
        let ast = &parsed.ast;
        /// What takes the place of some of the file
        struct Edit {
            at: Span,
            pieces: Vec<Piece>,
            holds: Holds,
            call: Written,
            indent: usize,
            is_own_line: bool,
            is_failed: bool,
        }
        let mut edits: Vec<Edit> = Vec::new();
        for &(call, outcome) in calls {
            let list = match *outcome {
                Outcome::Gave(list) => list,
                Outcome::Failed => 0,
                Outcome::Waits(_) => continue,
            };
            let is_wrong = matches!(outcome, Outcome::Failed);
            let written = self.written(file, call.span);
            let (shown, shown_span) = self.shown_at(file, call.span);
            let number = self.macros.place(shown, shown_span);
            let mut pieces = self.all_of(list).to_vec();
            for piece in &mut pieces {
                if let Piece::Token(Token { at, .. }) | Piece::Doc(Token { at, .. }) | Piece::Open(at) = piece
                    && (at.call == 0)
                {
                    at.call = number;
                }
            }
            let is_list = |stands: Stands| matches!(stands, Stands::Alone { .. } | Stands::Above(_));
            if is_wrong && is_list(call.stands) {
                self.macros.broken.insert(package);
            }
            if pieces.is_empty() && !is_list(call.stands) {
                let is_stmt = matches!(call.stands, Stands::Stmt { .. });
                if !is_wrong && !is_stmt {
                    let name = self.call_name(call);
                    errors.push(resolve::error(file, call.span, ResolveErrorKind::GaveNothing { name }));
                }
                if is_wrong || !is_stmt {
                    pieces.push(error_piece(written));
                }
            }
            let text = &self.sources.get(file).text;
            let line = text[..(call.span.start as usize)].rfind('\n').map_or(0, |at| at + 1);
            let indent = text[line..].len() - text[line..].trim_start_matches(' ').len();
            let mut edit = |at: Span, pieces: Vec<Piece>, holds: Holds, is_own_line: bool| {
                edits.push(Edit {
                    at,
                    pieces,
                    holds,
                    call: written,
                    indent,
                    is_own_line,
                    is_failed: is_wrong && !at.is_empty(),
                });
            };
            match call.stands {
                Stands::Expr => edit(call.span, pieces, Holds::Expr, false),
                Stands::Pattern => edit(call.span, pieces, Holds::Pattern, false),
                // An expression has the `;` after it. Statements have their own.
                Stands::Stmt { .. } if is_wrong || self.is_expr(list) || (pieces.len() == 1) => {
                    edit(call.span, pieces, Holds::Expr, false);
                }
                Stands::Stmt { end } | Stands::Alone { end } => {
                    edit(Span::new(call.span.start, end), pieces, Holds::List, false);
                }
                Stands::Above(item) => {
                    let text = &self.sources.get(file).text[(call.span.end as usize)..];
                    let blank = (text.len() - text.trim_start().len()) as u32;
                    edit(
                        Span::new(call.span.start, call.span.end + blank),
                        Vec::new(),
                        Holds::List,
                        false,
                    );
                    let end = ast[item].span.end;
                    edit(Span::new(end, end), pieces, Holds::List, true);
                }
            }
        }
        if edits.is_empty() {
            return None;
        }
        edits.sort_by_key(|edit| (edit.at.start, edit.at.end));
        let mut sections = Vec::with_capacity(2 * edits.len() + 1);
        let mut from = 0;
        for edit in &edits {
            sections.push(Section::Copy(Span::new(from, edit.at.start)));
            if edit.is_failed {
                sections.push(Section::Failed(edit.at));
            }
            if !edit.pieces.is_empty() {
                sections.push(Section::Result {
                    pieces: &edit.pieces,
                    holds: edit.holds,
                    call: edit.call,
                    indent: edit.indent,
                    is_own_line: edit.is_own_line,
                });
            }
            from = edit.at.end;
        }
        let source = self.sources.get(file);
        sections.push(Section::Copy(Span::new(from, source.text.len() as u32)));
        let path = source.path.clone();
        // What is wrong with the tokens of a file, or with an earlier call, is not found again.
        let mut said = self.macros.said.get(&file).cloned().unwrap_or_default();
        if !self.is_made(file) {
            let lexical = |own: &&Diagnostic| matches!(own.kind, DiagnosticKind::Lex(_));
            said.extend(self.file_ast(file).diagnostics.iter().filter(lexical).cloned());
        }
        said.append(&mut errors);
        Some(self.make_file(&path, file, &sections, said))
    }
}

/// What stands for a call that failed, about which nothing more is said.
fn error_piece(at: Written) -> Piece {
    Piece::Token(Token {
        kind: TokenKind::Error,
        text: None,
        at: Written {
            span: Span::new(at.span.start, at.span.start),
            mark: Mark::NONE,
            ..at
        },
        gap: Gap::Space,
    })
}

/// What is wrong in the declaration `def`, its body, and the names in both.
fn resolve_errors(db: &mut Db, def: DefId) -> Vec<Diagnostic> {
    let mut errors = db.resolution(def).diagnostics.clone();
    errors.extend(crate::types::check::check(db, def));
    errors.extend_from_slice(&db.body(def).diagnostics);
    errors.extend_from_slice(&db.mir(def).diagnostics);
    errors
}
