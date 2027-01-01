use super::*;
use crate::lexer::tokenize;

/// Renders AST nodes as S-expressions so tests can state tree shape compactly.
struct Printer<'a> {
    ast: &'a Ast,
    interner: &'a Interner,
}

impl Printer<'_> {
    fn name(&self, ident: Ident) -> String {
        self.interner.resolve(ident.name).to_string()
    }

    fn list(&self, exprs: &[ExprId]) -> String {
        exprs.iter().map(|&e| self.expr(e)).collect::<Vec<_>>().join(" ")
    }

    fn opt(&self, expr: Option<ExprId>) -> String {
        expr.map_or_else(|| "_".to_string(), |e| self.expr(e))
    }

    fn label(&self, label: Option<Ident>) -> String {
        label.map_or_else(String::new, |l| format!(":{} ", self.name(l)))
    }

    fn field_name(&self, name: FieldName) -> String {
        match name {
            FieldName::Named(ident) => self.name(ident),
            FieldName::Index { index, .. } => index.to_string(),
        }
    }

    fn lit(&self, lit: Lit) -> String {
        match lit {
            Lit::Int(value) => value.to_string(),
            Lit::Float(bits) => format!("{:?}", f64::from_bits(bits)),
            Lit::Str(symbol) => format!("{:?}", self.interner.resolve(symbol)),
            Lit::Char(c) => format!("{c:?}"),
            Lit::Bool(b) => b.to_string(),
            Lit::CStr(symbol) => format!("c{:?}", self.interner.resolve(symbol)),
        }
    }

    fn un_op(op: UnOp) -> &'static str {
        match op {
            UnOp::Neg => "-",
            UnOp::BitNot => "~",
            UnOp::Not => "not",
            UnOp::Deref => "*",
            UnOp::RawMut => "*mut",
            UnOp::RawOwn => "*own",
            UnOp::Optional => "?",
            UnOp::Try => "try",
            UnOp::Comptime => "comptime",
        }
    }

    fn bin_op(op: BinOp) -> &'static str {
        match op {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Concat => "++",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::AddWrap => "+%",
            BinOp::SubWrap => "-%",
            BinOp::MulWrap => "*%",
            BinOp::AddSat => "+|",
            BinOp::SubSat => "-|",
            BinOp::MulSat => "*|",
            BinOp::ShlSat => "<<|",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "and",
            BinOp::Or => "or",
        }
    }

    fn block(&self, block: &Block) -> String {
        let mut parts: Vec<String> = self.ast.list(block.stmts).iter().map(|&s| self.stmt(s)).collect();
        if let Some(tail) = block.tail {
            parts.push(self.expr(tail));
        }
        format!("{{{}}}", parts.join(" "))
    }

    fn cond(&self, cond: List<Cond>) -> String {
        let parts: Vec<String> = self.ast.list(cond).iter().map(|&part| self.cond_part(part)).collect();
        parts.join(", ")
    }

    fn cond_part(&self, part: Cond) -> String {
        match part {
            Cond::Expr(e) => self.expr(e),
            Cond::Bind { mutable, pat, value } => {
                format!("({}{} := {})", mutability(mutable), self.pat(pat), self.expr(value))
            }
        }
    }

    fn field_path(&self, names: List<FieldName>) -> String {
        let names: Vec<String> = self.ast.list(names).iter().map(|&n| self.field_name(n)).collect();
        names.join(".")
    }

    fn origin(&self, origin: Origin) -> String {
        let dot = if origin.path.is_empty() { "" } else { "." };
        format!("{}{dot}{}", self.name(origin.name), self.field_path(origin.path))
    }

    fn quals(&self, quals: FnQuals) -> String {
        let mut out = String::new();
        if quals.is_unsafe {
            out.push_str("unsafe ");
        }
        if let Some(abi) = quals.abi {
            out.push_str(&format!("extern {:?} ", self.name(abi)));
        }
        out
    }

    fn generics(&self, params: List<GenericParam>) -> String {
        let params: Vec<String> = self
            .ast
            .list(params)
            .iter()
            .map(|param| match param.kind {
                GenericKind::Value(Some(ty)) => format!("{}: {}", self.name(param.name), self.expr(ty)),
                GenericKind::Origin { outlives: Some(origin) } => {
                    format!("{}: {}", self.name(param.name), self.origin(origin))
                }
                GenericKind::Value(None) | GenericKind::Origin { outlives: None } => self.name(param.name),
            })
            .collect();
        params.join(", ")
    }

    fn preds(&self, preds: List<WherePred>) -> String {
        let preds: Vec<String> = self
            .ast
            .list(preds)
            .iter()
            .map(|pred| match *pred {
                WherePred::Expr(expr) => self.expr(expr),
                WherePred::Bound { subject, bound } => format!("(: {} {})", self.expr(subject), self.expr(bound)),
                WherePred::Outlives { origin, bound } => format!("(: {} {})", self.origin(origin), self.origin(bound)),
            })
            .collect();
        preds.join(" ")
    }

    fn asm(&self, asm: &AsmBlock) -> String {
        let binds: Vec<String> = self
            .ast
            .list(asm.binds)
            .iter()
            .map(|b| {
                let value = match b.value {
                    AsmValue::In(value) => self.expr(value),
                    AsmValue::Out(place) => format!("mut {}", self.expr(place)),
                    AsmValue::Changed => "_".to_string(),
                };
                format!("{}: {value}", self.name(b.reg))
            })
            .collect();
        let items: Vec<String> = self
            .ast
            .list(asm.items)
            .iter()
            .map(|item| self.asm_item(item))
            .collect();
        format!(
            "(asm {} [{}] {})",
            self.name(asm.isa),
            binds.join(", "),
            items.join(" ")
        )
    }

    fn asm_item(&self, item: &AsmItem) -> String {
        match *item {
            AsmItem::Label(name) => format!("{}:", self.name(name)),
            AsmItem::Inst { prefixes, mnemonic, operands, .. } => {
                let mut parts: Vec<String> = self.ast.list(prefixes).iter().map(|&p| self.name(p)).collect();
                parts.push(self.name(mnemonic));
                parts.extend(self.ast.list(operands).iter().map(|op| self.asm_operand(op)));
                format!("({})", parts.join(" "))
            }
        }
    }

    fn asm_mask(&self, mask: AsmMask) -> String {
        format!("{{{}}}{}", self.name(mask.reg), if mask.zeroing { "{z}" } else { "" })
    }

    fn asm_operand(&self, operand: &AsmOperand) -> String {
        match *operand {
            AsmOperand::Expr(expr) => self.expr(expr),
            AsmOperand::Writeback(reg) => format!("(! {})", self.expr(reg)),
            AsmOperand::Mem(mem) => format!(
                "{}[{}]{}{}{}{}",
                mem.segment.map_or_else(String::new, |s| format!("{}:", self.name(s))),
                self.expr(mem.address),
                if mem.writeback { "!" } else { "" },
                mem.broadcast
                    .map_or_else(String::new, |b| format!("{{{}}}", self.name(b))),
                mem.mask.map_or_else(String::new, |m| self.asm_mask(m)),
                mem.width.map_or_else(String::new, |w| format!(":{}", self.expr(w))),
            ),
            AsmOperand::RegList { regs, lane, caret } => format!(
                "{{{}}}{}{}",
                self.list(self.ast.list(regs)),
                lane.map_or_else(String::new, |l| format!("[{}]", self.expr(l))),
                if caret { "^" } else { "" }
            ),
            AsmOperand::Modified { name, amount } => format!("({} {})", self.name(name), self.expr(amount)),
            AsmOperand::Masked { reg, mask } => format!("{}{}", self.expr(reg), self.asm_mask(mask)),
            AsmOperand::Rounding(name) => format!("{{{}}}", self.name(name)),
        }
    }

    fn param(&self, param: &Param) -> String {
        let comptime = if param.comptime { "comptime " } else { "" };
        let fields: Vec<String> = self
            .ast
            .list(param.fields)
            .iter()
            .map(|field| self.field_path(field.names))
            .collect();
        match param.ty {
            Some(ty) if !fields.is_empty() => {
                format!("{}: {} {{{}}}", self.pat(param.pat), self.expr(ty), fields.join(", "))
            }
            Some(ty) => format!("{comptime}{}: {}", self.pat(param.pat), self.expr(ty)),
            None => format!("{comptime}{}", self.pat(param.pat)),
        }
    }

    fn fields(&self, fields: &[FieldDecl]) -> String {
        fields
            .iter()
            .map(|field| {
                let vis = if field.vis == Visibility::Pub { "pub " } else { "" };
                match (field.name, field.ty) {
                    (Some(name), Some(ty)) => format!("{vis}{}: {}", self.name(name), self.expr(ty)),
                    (Some(name), None) => match field.value {
                        Some(value) => format!("{vis}{} = {}", self.name(name), self.expr(value)),
                        None => format!("{vis}{}", self.name(name)),
                    },
                    (None, Some(ty)) => format!("{vis}{}", self.expr(ty)),
                    (None, None) => "?".to_string(),
                }
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn expr(&self, id: ExprId) -> String {
        match &self.ast[id].kind {
            ExprKind::Lit(lit) => self.lit(*lit),
            ExprKind::Suffixed { lit, ty } => format!("{}{ty}", self.lit(*lit)),
            ExprKind::Name(ident) => self.name(*ident),
            ExprKind::SelfType => "Self".to_string(),
            ExprKind::Path { base, name } => format!("(:: {} {})", self.expr(*base), self.name(*name)),
            ExprKind::Field { base, name } => format!("(. {} {})", self.expr(*base), self.field_name(*name)),
            ExprKind::OptField { base, name } => format!("(?. {} {})", self.expr(*base), self.field_name(*name)),
            ExprKind::Call { callee, inferred, args } => {
                let mut out = format!("(call {}", self.expr(*callee));
                if let Some(inferred) = inferred {
                    out.push_str(&format!(" <{}>", self.list(self.ast.list(*inferred))));
                }
                for &arg in self.ast.list(*args) {
                    out.push(' ');
                    out.push_str(&self.expr(arg));
                }
                out.push(')');
                out
            }
            ExprKind::Instantiate { base, inferred } => {
                format!("(inst {} <{}>)", self.expr(*base), self.list(self.ast.list(*inferred)))
            }
            ExprKind::Macro { .. } => "(macro)".to_string(),
            ExprKind::Builtin { name, args } => {
                let mut out = format!("(@{}", self.name(*name));
                for &arg in self.ast.list(*args) {
                    out.push(' ');
                    out.push_str(&self.expr(arg));
                }
                out.push(')');
                out
            }
            ExprKind::Index { base, index } => format!("(index {} {})", self.expr(*base), self.expr(*index)),
            ExprKind::StructLit { ty, fields } => {
                let ty = ty.map_or_else(|| ".".to_string(), |t| self.expr(t));
                let fields: Vec<String> = self
                    .ast
                    .list(*fields)
                    .iter()
                    .map(|f| match f {
                        FieldInit::Named { name, value } => format!("{}: {}", self.name(*name), self.expr(*value)),
                        FieldInit::Positional(value) => self.expr(*value),
                        FieldInit::Default(_) => "...".to_string(),
                    })
                    .collect();
                format!("(lit {} {{{}}})", ty, fields.join(", "))
            }
            ExprKind::Variant(name) => format!(".{}", self.name(*name)),
            ExprKind::Array(elems) => format!("[{}]", self.list(self.ast.list(*elems))),
            ExprKind::ArrayType { elem, len } => format!("[{}; {}]", self.expr(*elem), self.expr(*len)),
            ExprKind::ArrayRepeat { elem, len } => format!("[{} ** {}]", self.expr(*elem), self.expr(*len)),
            ExprKind::Origin(origin) => self.origin(*origin),
            ExprKind::Ref { mutable, origin, operand } => {
                let origin = origin.map_or_else(String::new, |o| format!("{} ", self.origin(o)));
                let op = if *mutable { "&mut" } else { "&" };
                format!("({op} {origin}{})", self.expr(*operand))
            }
            ExprKind::Unary { op, operand } => format!("({} {})", Self::un_op(*op), self.expr(*operand)),
            ExprKind::Binary { op, lhs, rhs } => {
                format!("({} {} {})", Self::bin_op(*op), self.expr(*lhs), self.expr(*rhs))
            }
            ExprKind::Is { lhs, set } => {
                let parts: Vec<String> = self.ast.list(*set).iter().map(|&part| self.set_part(part)).collect();
                format!("(is {} {})", self.expr(*lhs), parts.join(" | "))
            }
            ExprKind::Result { ok, error } => format!("(!! {} {})", self.expr(*ok), self.expr(*error)),
            ExprKind::Cast { expr, ty } => format!("(as {} {})", self.expr(*expr), self.expr(*ty)),
            ExprKind::Catch { lhs, binding, handler } => match binding {
                Some(pat) => format!(
                    "(catch {} |{}| {})",
                    self.expr(*lhs),
                    self.pat(*pat),
                    self.expr(*handler)
                ),
                None => format!("(catch {} {})", self.expr(*lhs), self.expr(*handler)),
            },
            ExprKind::Assign { lhs, rhs } => format!("(= {} {})", self.expr(*lhs), self.expr(*rhs)),
            ExprKind::CompoundAssign { op, lhs, rhs } => {
                format!("({}= {} {})", Self::bin_op(*op), self.expr(*lhs), self.expr(*rhs))
            }
            ExprKind::Range { start, end, is_count, inclusive } => {
                let op = match (*is_count, *inclusive) {
                    (false, false) => "..",
                    (false, true) => "..=",
                    (true, false) => "..+",
                    (true, true) => "..+=",
                };
                format!("({} {} {})", op, self.opt(*start), self.opt(*end))
            }
            ExprKind::Paren(e) => format!("(paren {})", self.expr(*e)),
            ExprKind::Spread(e) => format!("(... {})", self.expr(*e)),
            ExprKind::Block(block) => self.block(block),
            ExprKind::Unsafe(block) => format!("(unsafe {})", self.block(block)),
            ExprKind::If { cond, then, otherwise } => match otherwise {
                Some(e) => format!("(if {} {} {})", self.cond(*cond), self.block(then), self.expr(*e)),
                None => format!("(if {} {})", self.cond(*cond), self.block(then)),
            },
            ExprKind::Match { scrutinee, arms } => {
                let arms: Vec<String> = self
                    .ast
                    .list(*arms)
                    .iter()
                    .map(|arm| match arm.guard {
                        Some(guard) => {
                            format!(
                                "({} if {} => {})",
                                self.pat(arm.pat),
                                self.expr(guard),
                                self.expr(arm.body)
                            )
                        }
                        None => format!("({} => {})", self.pat(arm.pat), self.expr(arm.body)),
                    })
                    .collect();
                format!("(match {} {})", self.expr(*scrutinee), arms.join(" "))
            }
            ExprKind::While { label, cond, body } => {
                format!(
                    "(while {}{} {})",
                    self.label(*label),
                    self.cond(*cond),
                    self.block(body)
                )
            }
            ExprKind::For { label, pat, iter, body } => format!(
                "(for {}{} {} {})",
                self.label(*label),
                self.pat(*pat),
                self.expr(*iter),
                self.block(body)
            ),
            ExprKind::Loop { label, body } => format!("(loop {}{})", self.label(*label), self.block(body)),
            ExprKind::Break { label, value } => match value {
                Some(v) => format!("(break {}{})", self.label(*label), self.expr(*v)),
                None => format!("(break {})", self.label(*label)).replace(" )", ")"),
            },
            ExprKind::Continue { label } => format!("(continue {})", self.label(*label)).replace(" )", ")"),
            ExprKind::Return(value) => match value {
                Some(v) => format!("(return {})", self.expr(*v)),
                None => "(return)".to_string(),
            },
            ExprKind::Closure { moves, params, ret, body } => {
                let moves = if *moves { "move " } else { "" };
                let params: Vec<String> = self.ast.list(*params).iter().map(|p| self.param(p)).collect();
                match ret {
                    Some(ret) => format!(
                        "({moves}|{}|: {} {})",
                        params.join(", "),
                        self.expr(*ret),
                        self.expr(*body)
                    ),
                    None => format!("({moves}|{}| {})", params.join(", "), self.expr(*body)),
                }
            }
            ExprKind::FnType { call, quals, params, ret } => {
                let call = match call {
                    CallBy::Shared => "",
                    CallBy::Mut => "mut ",
                    CallBy::Move => "move ",
                };
                let params: Vec<String> = self
                    .ast
                    .list(*params)
                    .iter()
                    .map(|param| match param.name {
                        Some(name) => format!("{}: {}", self.name(name), self.expr(param.ty)),
                        None => self.expr(param.ty),
                    })
                    .collect();
                format!(
                    "({call}{}fn ({}) {})",
                    self.quals(*quals),
                    params.join(" "),
                    self.opt(*ret)
                )
            }
            ExprKind::StructType { fields } => format!("(struct {{{}}})", self.fields(self.ast.list(*fields))),
            ExprKind::UnionType { fields } => format!("(union {{{}}})", self.fields(self.ast.list(*fields))),
            ExprKind::TypeType { bounds } => match bounds {
                Some(bounds) => format!("(type {})", self.list(self.ast.list(*bounds))),
                None => "type".to_string(),
            },
            ExprKind::Error => "<error>".to_string(),
        }
    }

    fn set_part(&self, part: SetPart) -> String {
        match part {
            SetPart::One(expr) => self.expr(expr),
            SetPart::Range { start, end, inclusive } => {
                let op = if inclusive { "..=" } else { ".." };
                format!("({op} {} {})", self.opt(start), self.opt(end))
            }
        }
    }

    fn pat(&self, id: PatId) -> String {
        match &self.ast[id].kind {
            PatKind::Macro(call) => self.expr(*call),
            PatKind::Wild => "_".to_string(),
            PatKind::Bind { name, mutable } => {
                format!("{}{}", mutability(*mutable), self.name(*name))
            }
            PatKind::Lit(e) | PatKind::Path(e) => self.expr(*e),
            &PatKind::Range { start, end, inclusive } => self.set_part(SetPart::Range { start, end, inclusive }),
            PatKind::Struct { ty, fields, rest } => {
                let ty = ty.map_or_else(|| ".".to_string(), |t| self.expr(t));
                let mut parts: Vec<String> = self
                    .ast
                    .list(*fields)
                    .iter()
                    .map(|f| match f {
                        FieldPat::Named { name, pat } => format!("{}: {}", self.name(*name), self.pat(*pat)),
                        FieldPat::Positional(pat) => self.pat(*pat),
                        FieldPat::Comptime { tag, pat } => format!("{}: {}", self.pat(*tag), self.pat(*pat)),
                    })
                    .collect();
                if *rest {
                    parts.push("..".to_string());
                }
                format!("(pat {} {{{}}})", ty, parts.join(", "))
            }
            PatKind::Variant(name) => format!(".{}", self.name(*name)),
            PatKind::Comptime(name) => format!("comptime {}", self.name(*name)),
            PatKind::Slice(elems) => {
                let elems: Vec<String> = self.ast.list(*elems).iter().map(|&e| self.pat(e)).collect();
                format!("[{}]", elems.join(" "))
            }
            PatKind::Rest { name, mutable } => {
                format!(
                    "..{}{}",
                    mutability(*mutable),
                    name.map_or_else(String::new, |n| self.name(n))
                )
            }
            PatKind::Or(alts) => {
                format!(
                    "(| {})",
                    self.ast
                        .list(*alts)
                        .iter()
                        .map(|&a| self.pat(a))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            }
            PatKind::Present(inner) => format!("(! {})", self.pat(*inner)),
            PatKind::Error => "<error>".to_string(),
        }
    }

    fn stmt(&self, id: StmtId) -> String {
        match self.ast[id].kind {
            StmtKind::Decl { mutable, pat, ty, value, otherwise } => {
                let mut out = format!("(decl {}{}", mutability(mutable), self.pat(pat));
                if let Some(ty) = ty {
                    out.push_str(&format!(": {}", self.expr(ty)));
                }
                if let Some(value) = value {
                    out.push_str(&format!(" = {}", self.expr(value)));
                }
                if let Some(otherwise) = otherwise {
                    out.push_str(&format!(" else {}", self.expr(otherwise)));
                }
                out.push(')');
                out
            }
            StmtKind::Comptime { pat, ty, value } => {
                let ty = ty.map_or_else(String::new, |ty| format!(": {}", self.expr(ty)));
                format!("(comptime {}{ty} = {})", self.pat(pat), self.expr(value))
            }
            StmtKind::Expr { expr, semi } => {
                if semi {
                    format!("{};", self.expr(expr))
                } else {
                    self.expr(expr)
                }
            }
            StmtKind::Item(item) => format!("(item {})", self.item_name(item)),
            StmtKind::Defer { on_error, binding, body } => {
                let word = if on_error { "errdefer" } else { "defer" };
                let binding = binding.map_or_else(String::new, |pat| format!("|{}| ", self.pat(pat)));
                format!("({word} {binding}{})", self.expr(body))
            }
            StmtKind::Asm(asm) => self.asm(&asm),
        }
    }

    fn item_name(&self, id: ItemId) -> String {
        match &self.ast[id].kind {
            ItemKind::Macro(call) => self.expr(*call),
            ItemKind::Fn(decl) => format!("fn {}", self.name(decl.name)),
            ItemKind::Struct(decl) => format!("struct {}", self.name(decl.name)),
            ItemKind::Union(decl) => format!("union {}", self.name(decl.name)),
            ItemKind::Trait(decl) => format!("trait {}", self.name(decl.name)),
            ItemKind::Impl(_) => "impl".to_string(),
            ItemKind::Const(decl) => format!("const {}", self.name(decl.name)),
            ItemKind::Static(decl) => format!("static {}", self.name(decl.name)),
            ItemKind::Use(_) => "use".to_string(),
            ItemKind::Mod(decl) => format!("mod {}", self.name(decl.name)),
            ItemKind::ForeignType(name) => format!("extern struct {}", self.name(*name)),
            ItemKind::Foreign(_) => "extern".to_string(),
            ItemKind::Comptime(own) => format!("comptime {}", self.expr(own.block)),
        }
    }
}

/// `mut ` for what is mutable, and nothing otherwise.
fn mutability(mutable: bool) -> &'static str {
    if mutable { "mut " } else { "" }
}

struct Parsed {
    out: ParseOutput,
    interner: Interner,
}

impl Parsed {
    fn printer(&self) -> Printer<'_> {
        Printer { ast: &self.out.ast, interner: &self.interner }
    }

    fn item(&self, index: usize) -> &Item {
        &self.out.ast[self.out.ast.list(self.out.ast.root)[index]]
    }

    fn name(&self, ident: Ident) -> &str {
        self.interner.resolve(ident.name)
    }

    fn errors(&self) -> Vec<ParseErrorKind> {
        self.out.errors.iter().map(|e| e.kind).collect()
    }
}

fn parse_src(src: &str) -> Parsed {
    let mut interner = Interner::new();
    let lexed = tokenize(src, &mut interner).expect("test sources are small");
    assert!(lexed.errors.is_empty(), "lex errors: {:?}", lexed.errors);
    let out = parse(src, lexed, &mut interner);
    Parsed { out, interner }
}

fn parse_ok(src: &str) -> Parsed {
    let parsed = parse_src(src);
    assert!(
        parsed.out.errors.is_empty(),
        "parse errors in {src:?}: {:?}",
        parsed.out.errors
    );
    parsed
}

/// Renders the value of `const X = <src>;`.
fn expr(src: &str) -> String {
    let parsed = parse_ok(&format!("const X = {src};"));
    let ItemKind::Const(decl) = &parsed.item(0).kind else { panic!("not a const") };
    parsed.printer().expr(decl.value.expect("value"))
}

/// Renders the body of `fn f() { <src> }`.
fn body(src: &str) -> String {
    let parsed = parse_ok(&format!("fn f() {{ {src} }}"));
    let ItemKind::Fn(decl) = &parsed.item(0).kind else { panic!("not a fn") };
    parsed.printer().block(decl.body.as_ref().expect("body"))
}

fn errors(src: &str) -> Vec<ParseErrorKind> {
    parse_src(src).errors()
}

fn expr_errors(src: &str) -> Vec<ParseErrorKind> {
    errors(&format!("const X = {src};"))
}

#[test]
fn literals() {
    assert_eq!(expr("42"), "42");
    assert_eq!(expr("0xFF"), "255");
    assert_eq!(expr("0b1010"), "10");
    assert_eq!(expr("0o17"), "15");
    assert_eq!(expr("1_000"), "1000");
    assert_eq!(expr("18446744073709551615"), "18446744073709551615");
    assert_eq!(expr("1.5"), "1.5");
    assert_eq!(expr("2.5e-3"), "0.0025");
    assert_eq!(expr("1e_1_0"), "10000000000.0");
    assert_eq!(expr(r#""a\n\x41\u{1F600}""#), r#""a\nA😀""#);
    assert_eq!(expr(r"'\''"), r"'\''");
    assert_eq!(expr("true"), "true");
    assert_eq!(expr(r#"c"main""#), r#"c"main""#);
}

#[test]
fn precedence_of_binary_operators() {
    assert_eq!(expr("a + b * c"), "(+ a (* b c))");
    assert_eq!(expr("a - b - c"), "(- (- a b) c)");
    assert_eq!(expr("a ++ b ++ c"), "(++ (++ a b) c)");
    assert_eq!(expr("a + b ++ c"), "(++ (+ a b) c)");
    assert_eq!(expr("a << b + c"), "(<< a (+ b c))");
    assert_eq!(expr("a & b << c"), "(& a (<< b c))");
    assert_eq!(expr("a ^ b & c"), "(^ a (& b c))");
    assert_eq!(expr("a | b ^ c"), "(| a (^ b c))");
    assert_eq!(expr("x & MASK == 0"), "(== (& x MASK) 0)");
    assert_eq!(expr("a == b and c != d"), "(and (== a b) (!= c d))");
    assert_eq!(expr("a and b or c and d"), "(or (and a b) (and c d))");
    assert_eq!(expr("not a == b"), "(not (== a b))");
    assert_eq!(expr("not a and b"), "(and (not a) b)");
    assert_eq!(expr("not not a"), "(not (not a))");
    assert_eq!(expr("a * b as u8"), "(* a (as b u8))");
    assert_eq!(expr("-x as u8"), "(as (- x) u8)");
    assert_eq!(expr("x as u8 as u16"), "(as (as x u8) u16)");
    assert_eq!(expr("a < b"), "(< a b)");
    assert_eq!(expr("a >> b >= c"), "(>= (>> a b) c)");
    assert_eq!(expr("T is type(Copy)"), "(is T (type Copy))");
}

#[test]
fn comparisons_do_not_chain() {
    assert_eq!(expr_errors("a < b < c"), vec![ParseErrorKind::ChainedComparison]);
    assert_eq!(expr_errors("a == b == c"), vec![ParseErrorKind::ChainedComparison]);
    assert_eq!(expr_errors("a is B is C"), vec![ParseErrorKind::ChainedComparison]);
}

#[test]
fn ranges_and_assignment() {
    assert_eq!(expr("a..b"), "(.. a b)");
    assert_eq!(expr("a..=b"), "(..= a b)");
    assert_eq!(expr("..b"), "(.. _ b)");
    assert_eq!(expr("a.."), "(.. a _)");
    assert_eq!(expr(".."), "(.. _ _)");
    assert_eq!(expr("a + 1..b * 2"), "(.. (+ a 1) (* b 2))");
    assert_eq!(expr("a or b..c"), "(.. (or a b) c)");
    assert_eq!(expr("a..+b"), "(..+ a b)");
    assert_eq!(expr("a..+=b"), "(..+= a b)");
    assert_eq!(expr("a..+b * c"), "(..+ a (* b c))");
    assert_eq!(expr("a = b = c"), "(= a (= b c))");
    assert_eq!(expr("a += b * 2"), "(+= a (* b 2))");
    assert_eq!(expr("a <<= 1"), "(<<= a 1)");
    assert_eq!(expr("a >>= 1"), "(>>= a 1)");
    assert_eq!(expr_errors("a..="), vec![ParseErrorKind::InclusiveRangeWithoutEnd]);
    assert_eq!(expr_errors("..+b"), vec![ParseErrorKind::CountWithoutStart(tt![..+])]);
    assert_eq!(expr_errors("a..+").len(), 1);
}

#[test]
fn prefix_operators() {
    assert_eq!(expr("-a.b"), "(- (. a b))");
    assert_eq!(expr("~x"), "(~ x)");
    assert_eq!(expr("*p"), "(* p)");
    assert_eq!(expr("*?T"), "(* (? T))");
    assert_eq!(expr("?*T"), "(? (* T))");
    assert_eq!(expr("&mut x.y"), "(&mut (. x y))");
    assert_eq!(expr("&&T"), "(& (& T))");
    assert_eq!(expr("&&mut x"), "(& (&mut x))");
    assert_eq!(expr("a & &b"), "(& a (& b))");
    assert_eq!(expr_errors("!a"), vec![ParseErrorKind::BangNot]);
    assert_eq!(
        expr_errors("&else T"),
        vec![ParseErrorKind::Expected { expected: "expression", found: tt![else] }]
    );
    assert_eq!(expr("*mut u8"), "(*mut u8)");
    assert_eq!(expr("*[T]"), "(* [T])");
    assert_eq!(expr("try load(path)"), "(try (call load path))");
    assert_eq!(expr("try a + b"), "(+ (try a) b)");
    assert_eq!(expr("comptime f(x) + 1"), "(+ (comptime (call f x)) 1)");
    assert_eq!(expr("comptime { 1 }"), "(comptime {1})");
}

#[test]
fn postfix_operators() {
    assert_eq!(expr("a.b.c"), "(. (. a b) c)");
    assert_eq!(expr("t.0.1"), "(. (. t 0) 1)");
    assert_eq!(expr("a?.b"), "(?. a b)");
    assert_eq!(expr("a?.0"), "(?. a 0)");
    assert_eq!(expr("opt?.method()"), "(call (?. opt method))");
    assert_eq!(expr("x.f(a, b)"), "(call (. x f) a b)");
    assert_eq!(expr("(x.f)(a)"), "(call (paren (. x f)) a)");
    assert_eq!(expr("a[i][j]"), "(index (index a i) j)");
    assert_eq!(expr("&s[a..b]"), "(& (index s (.. a b)))");
    assert_eq!(expr("Color::Red"), "(:: Color Red)");
    assert_eq!(expr("engine::math::Vec2"), "(:: (:: engine math) Vec2)");
    assert_eq!(expr("T::Output"), "(:: T Output)");
    assert_eq!(expr("Vec2::new(1.0, 2.0)"), "(call (:: Vec2 new) 1.0 2.0)");
    assert_eq!(expr("@alloc(x)"), "(@alloc x)");
    assert_eq!(expr("@take(x).y"), "(. (@take x) y)");
    assert_eq!(expr("f(a,)"), "(call f a)");
}

#[test]
fn explicit_inference_arguments() {
    assert_eq!(expr("max<f32>(1.0, 2.0)"), "(call max <f32> 1.0 2.0)");
    assert_eq!(expr("f<A, B>(x)"), "(call f <A B> x)");
    assert_eq!(expr("f<List(T)>(x)"), "(call f <(call List T)> x)");
    assert_eq!(expr("x.cast<int>()"), "(call (. x cast) <int>)");
    assert_eq!(expr("f<g<int>(1)>(2)"), "(call f <(call g <int> 1)> 2)");
    assert_eq!(expr("a < b"), "(< a b)");
    assert_eq!(expr("a < b and c > d"), "(and (< a b) (> c d))");
    assert_eq!(expr("a < (b)"), "(< a (paren b))");
    assert_eq!(expr("f<List(List(T))>(x)"), "(call f <(call List (call List T))> x)");
}

// rule: 3.5.3, 9.8.4
#[test]
fn explicit_inference_arguments_on_values() {
    // After a name or a path, a token that ends an expression and never
    // starts one makes the arguments explicit.
    assert_eq!(body("f := pick<int>;"), "{(decl f = (inst pick <int>))}");
    assert_eq!(expr("apply(size<i32>)"), "(call apply (inst size <i32>))");
    assert_eq!(expr("[size<u8>, size<i64>]"), "[(inst size <u8>) (inst size <i64>)]");
    assert_eq!(expr("m::f<A, B> == g"), "(== (inst (:: m f) <A B>) g)");
    assert_eq!(expr("f<List(T)>"), "(inst f <(call List T)>)");
    // A token that may start an operand leaves two comparisons.
    assert_eq!(expr("g(a < b, c > d)"), "(call g (< a b) (> c d))");
    assert_eq!(expr("g(a < b, c > .Red)"), "(call g (< a b) (> c .Red))");
    assert_eq!(expr("g(a < b, c > -1)"), "(call g (< a b) (> c (- 1)))");
    assert_eq!(expr("g(a < b, c > &d)"), "(call g (< a b) (> c (& d)))");
    assert_eq!(expr("g(a < b, c > [1])"), "(call g (< a b) (> c [1]))");
    // A field takes explicit arguments only before a call.
    assert_eq!(
        expr_errors("x.f<int>").first(),
        Some(&ParseErrorKind::ChainedComparison)
    );
}

#[test]
fn split_closing_angles_in_inference() {
    assert_eq!(expr("a < b >> c"), "(< a (>> b c))");
    assert_eq!(expr_errors("a < b >= c"), vec![ParseErrorKind::ChainedComparison]);
    assert_eq!(expr("f<T>(x) >> 1"), "(>> (call f <T> x) 1)");
}

#[test]
fn struct_literals() {
    assert_eq!(expr("Vec2 { x: 1.0, y }"), "(lit Vec2 {x: 1.0, y})");
    assert_eq!(expr(".{ x: 1.0, y: 2.0 }"), "(lit . {x: 1.0, y: 2.0})");
    assert_eq!(expr(".{ idle }"), "(lit . {idle})");
    assert_eq!(expr(".{ a / b, a % b }"), "(lit . {(/ a b), (% a b)})");
    assert_eq!(expr(".{}"), "(lit . {})");
    assert_eq!(
        expr("Grid(f32, 8, 8) { cells: c }"),
        "(lit (call Grid f32 8 8) {cells: c})"
    );
    assert_eq!(expr("a::B { x }"), "(lit (:: a B) {x})");
    assert_eq!(expr("Self { x: 1 }"), "(lit Self {x: 1})");
    assert_eq!(expr(".Red"), ".Red");
    assert_eq!(
        expr(".{ outer: loop { break 1; } }"),
        "(lit . {outer: (loop {(break 1);})})"
    );
}

// rule: 2.4.6
#[test]
fn spreads_in_arguments_and_positional_fields() {
    assert_eq!(expr("f(a, ...t, b)"), "(call f a (... t) b)");
    assert_eq!(expr("x.f(...g())"), "(call (. x f) (... (call g)))");
    assert_eq!(expr(".{ 1, ...t[1..] }"), "(lit . {1, (... (index t (.. 1 _)))})");
    assert_eq!(
        expr_errors("...t"),
        [ParseErrorKind::Expected { expected: "expression", found: tt![...] }]
    );
}

// rule: 7.8.13
#[test]
fn a_decl_takes_arguments_as_a_path_does() {
    for (written, as_path) in [
        ("@decl(m, d)<i32>(x)", "f<i32>(x)"),
        ("@decl(m, d)<i32>", "f<i32>"),
        ("@decl(m, d)(x)", "f(x)"),
        ("@decl(m, d) < x", "f < x"),
    ] {
        assert_eq!(expr(written).replace(&expr("@decl(m, d)"), "f"), expr(as_path));
    }
    // Any other gives a value, which takes none.
    assert!(!expr_errors("@same(a, b)<i32>(x)").is_empty());
}

#[test]
fn struct_literal_restriction_in_conditions() {
    assert_eq!(body("if x == Foo { a }"), "{(if (== x Foo) {a})}");
    assert_eq!(body("while x < Limit { a; }"), "{(while (< x Limit) {a;})}");
    assert_eq!(body("for x in items { a; }"), "{(for x items {a;})}");
    assert_eq!(body("match v { _ => 1 }"), "{(match v (_ => 1))}");
    assert_eq!(
        body("if x == (Foo { a: 1 }) { a }"),
        "{(if (== x (paren (lit Foo {a: 1}))) {a})}"
    );
    assert_eq!(body("for i in 0.. { a; }"), "{(for i (.. 0 _) {a;})}");
    assert_eq!(body("if f(Foo { a: 1 }) { a }"), "{(if (call f (lit Foo {a: 1})) {a})}");
}

#[test]
fn arrays_and_types_as_expressions() {
    assert_eq!(expr("[1, 2, 3]"), "[1 2 3]");
    assert_eq!(expr("[]"), "[]");
    assert_eq!(expr("[u8; 16]"), "[u8; 16]");
    assert_eq!(expr("[0 ** 16]"), "[0 ** 16]");
    assert_eq!(expr("[a or b ** N + 1]"), "[(or a b) ** (+ N 1)]");
    assert_eq!(expr("[T; N + M]"), "[T; (+ N M)]");
    assert_eq!(expr("[T]"), "[T]");
    assert_eq!(expr("fn(A, B): R"), "(fn (A B) R)");
    assert_eq!(expr("fn()"), "(fn () _)");
    assert_eq!(expr("fn(int): fn(int): int"), "(fn (int) (fn (int) int))");
    assert_eq!(expr("fn(&Event): void"), "(fn ((& Event)) void)");
    assert_eq!(expr("struct { x: f32, pub y: f32 }"), "(struct {x: f32, pub y: f32})");
    assert_eq!(expr("struct { int, int }"), "(struct {int, int})");
    assert_eq!(
        expr("union { running: struct { timer: float }, idle }"),
        "(union {running: (struct {timer: float}), idle})"
    );
    assert_eq!(expr("union { x, y }"), "(union {x, y})");
    assert_eq!(expr("type"), "type");
    assert_eq!(expr("type(Eq, Hash)"), "(type Eq Hash)");
    assert_eq!(expr("List(*any(Draw))"), "(call List (* (call any Draw)))");
    assert_eq!(expr("type(fn(int): int)"), "(type (fn (int) int))");
}

#[test]
fn closures() {
    assert_eq!(expr("|x: f32| x * scale"), "(|x: f32| (* x scale))");
    assert_eq!(expr("|| 0"), "(|| 0)");
    assert_eq!(expr("|a, b| a + b"), "(|a, b| (+ a b))");
    assert_eq!(
        expr("|a: int, b: int|: int { a + b }"),
        "(|a: int, b: int|: int {(+ a b)})"
    );
    assert_eq!(expr("|.{ a, b }: Pair| a + b"), "(|(pat . {a, b}): Pair| (+ a b))");
    assert_eq!(expr("|mut x| x"), "(|mut x| x)");
    assert_eq!(expr("|e: &Event| log(e)"), "(|e: (& Event)| (call log e))");
    assert_eq!(expr_errors("|x|: int x"), vec![ParseErrorKind::ClosureReturnNeedsBlock]);
    assert_eq!(expr_errors("|x| -> int { x }"), vec![ParseErrorKind::ArrowReturnType]);
}

#[test]
fn optionals_errors_and_catch() {
    assert_eq!(expr("opt or other"), "(or opt other)");
    assert_eq!(expr("opt or return"), "(or opt (return))");
    assert_eq!(expr("a or b or c"), "(or (or a b) c)");
    assert_eq!(
        expr("load(p) catch |e| fallback(e)"),
        "(catch (call load p) |e| (call fallback e))"
    );
    assert_eq!(expr("load(p) catch empty()"), "(catch (call load p) (call empty))");
    assert_eq!(expr("a catch |e| b or c"), "(or (catch a |e| b) c)");
    assert_eq!(expr("a catch |e| b and c"), "(catch a |e| (and b c))");
    assert_eq!(expr("a catch || 0"), "(catch a (|| 0))");
    assert_eq!(
        expr_errors("a && b"),
        vec![ParseErrorKind::SymbolLogic { symbol: tt![&&], word: tt![and] }]
    );
    assert_eq!(
        expr_errors("a || b"),
        vec![ParseErrorKind::SymbolLogic { symbol: tt![||], word: tt![or] }]
    );
    assert_eq!(expr("opt or return x + 1"), "(or opt (return (+ x 1)))");
}

#[test]
fn control_flow() {
    assert_eq!(
        expr("if a { 1 } else if b { 2 } else { 3 }"),
        "(if a {1} (if b {2} {3}))"
    );
    assert_eq!(
        expr("if v! := find(id) { v } else { 0 }"),
        "(if ((! v) := (call find id)) {v} {0})"
    );
    assert_eq!(expr("if mut x := y { x }"), "(if (mut x := y) {x})");
    assert_eq!(
        body("while mut item! := queue.pop() { use_it(item); }"),
        "{(while (mut (! item) := (call (. queue pop))) {(call use_it item);})}"
    );
    assert_eq!(expr("loop { break; }"), "(loop {(break);})");
    assert_eq!(
        body("outer: for row in rows { continue :outer; }"),
        "{(for :outer row rows {(continue :outer);})}"
    );
    assert_eq!(
        body("outer: loop { break :outer cell; }"),
        "{(loop :outer {(break :outer cell);})}"
    );
    assert_eq!(
        expr("outer: while x { break :outer; }"),
        "(while :outer x {(break :outer);})"
    );
    assert_eq!(expr("unsafe { p }"), "(unsafe {p})");
    assert_eq!(
        expr("comptime if T is type(Copy) { a } else { b }"),
        "(comptime (if (is T (type Copy)) {a} {b}))"
    );
    assert_eq!(expr("return"), "(return)");
    assert_eq!(expr("{ x := 1; x }"), "{(decl x = 1) x}");
    // `defer` takes an expression ending in `;`, or a block, with or
    // without one.
    assert_eq!(
        body("defer close(f); defer { a(); } defer { b() }; x"),
        "{(defer (call close f)) (defer {(call a);}) (defer {(call b)}) x}"
    );
    assert_eq!(
        errors("fn f() { defer close(f) }"),
        vec![ParseErrorKind::Expected { expected: "`;`", found: tt!['}'] }]
    );
}

#[test]
fn match_arms() {
    assert_eq!(
        expr("match v { 1 => a, 2 | 3 => b, x if x > 4 => c, _ => d }"),
        "(match v (1 => a) ((| 2 3) => b) (x if (> x 4) => c) (_ => d))"
    );
    assert_eq!(
        expr("match v { a => { 1 } b => { 2 } }"),
        "(match v (a => {1}) (b => {2}))"
    );
    assert_eq!(
        expr("match v { a => if c { 1 } else { 2 } b => 3 }"),
        "(match v (a => (if c {1} {2})) (b => 3))"
    );
    assert_eq!(expr("match v { a => 1, }"), "(match v (a => 1))");
    assert_eq!(
        expr(
            "match &mut e.state { .{ running } => running.timer -= dt, .{ running: r } if r.timer < 0.0 => {}, State { idle } => {} }"
        ),
        "(match (&mut (. e state)) ((pat . {running}) => (-= (. running timer) dt)) ((pat . {running: r}) if (< (. r timer) 0.0) => {}) ((pat State {idle}) => {}))"
    );
    assert_eq!(
        expr_errors("match v { a => 1 b => 2 }"),
        vec![ParseErrorKind::Expected { expected: "`,`", found: tt![ident] }]
    );
}

#[test]
fn patterns() {
    let pat = |src: &str| {
        let rendered = expr(&format!("match v {{ {src} => 0 }}"));
        rendered
            .strip_prefix("(match v (")
            .and_then(|s| s.strip_suffix(" => 0))"))
            .expect("shape")
            .to_string()
    };
    assert_eq!(pat("_"), "_");
    assert_eq!(pat("x"), "x");
    assert_eq!(pat("mut x"), "mut x");
    assert_eq!(pat("LIMIT"), "LIMIT");
    assert_eq!(pat("-1"), "(- 1)");
    assert_eq!(pat("2.5"), "2.5");
    assert_eq!(pat("\"s\""), "\"s\"");
    assert_eq!(pat("'a'..='z'"), "(..= 'a' 'z')");
    assert_eq!(pat("0..10"), "(.. 0 10)");
    assert_eq!(pat("-5..=-1"), "(..= (- 5) (- 1))");
    assert_eq!(pat("MIN..=MAX"), "(..= MIN MAX)");
    assert_eq!(pat("Color::Red"), "(:: Color Red)");
    assert_eq!(pat(".Red"), ".Red");
    assert_eq!(pat("Vec2 { x, y: 0.0 }"), "(pat Vec2 {x, y: 0.0})");
    assert_eq!(pat(".{ x, .. }"), "(pat . {x, ..})");
    assert_eq!(pat(".{ mut x, y }"), "(pat . {mut x, y})");
    assert_eq!(pat(".{ a, b }"), "(pat . {a, b})");
    assert_eq!(pat("a::B { c }"), "(pat (:: a B) {c})");
    assert_eq!(pat("v!"), "(! v)");
    assert_eq!(pat(".{ a, b }!"), "(! (pat . {a, b}))");
    assert_eq!(pat(r#"c"x""#), r#"c"x""#);
    assert_eq!(pat("true | false"), "(| true false)");
    assert_eq!(pat("(a | b)!"), "(! (| a b))");
    assert_eq!(pat(".{ running: .{ timer } }"), "(pat . {running: (pat . {timer})})");
}

#[test]
fn statements() {
    assert_eq!(
        body("x := 1; mut y: int = 2; z: T;"),
        "{(decl x = 1) (decl mut y: int = 2) (decl z: T)}"
    );
    assert_eq!(body(".{ quot, rem } := t;"), "{(decl (pat . {quot, rem}) = t)}");
    assert_eq!(body("a; b"), "{a; b}");
    assert_eq!(body("if a { b } c"), "{(if a {b}) c}");
    assert_eq!(body("match x { _ => 1 } y"), "{(match x (_ => 1)) y}");
    assert_eq!(body("loop {} - 1"), "{(loop {}) (- 1)}");
    assert_eq!(body("x = if c { 1 } else { 2 };"), "{(= x (if c {1} {2}));}");
    assert_eq!(body(";; a;;"), "{a;}");
    assert_eq!(
        body("fn inner() {} struct S { a: int } inner()"),
        "{(item fn inner) (item struct S) (call inner)}"
    );
    assert_eq!(body("const N = 3; N"), "{(item const N) N}");
    assert_eq!(body("struct { a: int }"), "{(struct {a: int})}");
    assert_eq!(body("union(u8) E { a } union { b }"), "{(item union E) (union {b})}");
    assert_eq!(body("comptime { 1 } 2"), "{(comptime {1}) 2}");
    assert_eq!(body("comptime a := 1; a"), "{(comptime a = 1) a}");
    assert_eq!(body("comptime a: u8 = 1;"), "{(comptime a: u8 = 1)}");
    assert_eq!(
        errors("fn f() { comptime mut a := 1; comptime mut b: u8 = 1; }"),
        vec![ParseErrorKind::ComptimeMutDecl; 2]
    );
    assert_eq!(body("comptime for f in fs {} - 1"), "{(comptime (for f fs {})) (- 1)}");
    assert_eq!(
        errors("fn f() { a b }"),
        vec![ParseErrorKind::Expected { expected: "`;`", found: tt![ident] }]
    );
}

#[test]
fn functions() {
    let parsed = parse_ok(
        "pub fn clamp<T: type(Ord), U>(x: T, comptime N: int, .{ a, b }: Pair, mut y: int): T where T is type(Copy), U is type { x }",
    );
    let item = parsed.item(0);
    assert_eq!(item.vis, Visibility::Pub);
    let ItemKind::Fn(decl) = &item.kind else { panic!() };
    let p = parsed.printer();
    assert_eq!(parsed.name(decl.name), "clamp");
    assert_eq!(decl.generics.len(), 2);
    assert_eq!(p.generics(decl.generics), "T: (type Ord), U");
    let params: Vec<String> = parsed
        .out
        .ast
        .list(decl.params)
        .iter()
        .map(|param| p.param(param))
        .collect();
    assert_eq!(
        params,
        vec!["x: T", "comptime N: int", "(pat . {a, b}): Pair", "mut y: int"]
    );
    assert_eq!(p.opt(decl.ret), "T");
    assert_eq!(p.preds(decl.preds), "(is T (type Copy)) (is U type)");
    assert_eq!(p.block(decl.body.as_ref().unwrap()), "{x}");

    // `P: K` in a `where` states a fact; `==` stays an ordinary comparison.
    let parsed = parse_ok("fn f<I, J>(a: I, b: J) where I::Item: type(Ord), J::Item == I::Item {}");
    let ItemKind::Fn(decl) = &parsed.item(0).kind else { panic!() };
    assert_eq!(
        parsed.printer().preds(decl.preds),
        "(: (:: I Item) (type Ord)) (== (:: J Item) (:: I Item))"
    );

    let parsed = parse_ok("fn signature(x: int): int; fn f(): Vec2 { Vec2 { x: 1.0 } } fn g() {}");
    let ItemKind::Fn(sig) = &parsed.item(0).kind else { panic!() };
    assert!(sig.body.is_none());
    let ItemKind::Fn(f) = &parsed.item(1).kind else { panic!() };
    assert_eq!(parsed.printer().opt(f.ret), "Vec2");
    assert_eq!(
        parsed.printer().block(f.body.as_ref().unwrap()),
        "{(lit Vec2 {x: 1.0})}"
    );
    let ItemKind::Fn(g) = &parsed.item(2).kind else { panic!() };
    assert_eq!(g.ret, None);

    let parsed = parse_ok("fn divmod(a: int, b: int): struct { int, int } { .{ a / b, a % b } }");
    let ItemKind::Fn(decl) = &parsed.item(0).kind else { panic!() };
    assert_eq!(parsed.printer().opt(decl.ret), "(struct {int, int})");

    let parsed = parse_ok("fn concat<T, N: int, M: int>(a: [T; N], b: [T; M]): [T; N + M] { a ++ b }");
    let ItemKind::Fn(decl) = &parsed.item(0).kind else { panic!() };
    assert_eq!(parsed.printer().opt(decl.ret), "[T; (+ N M)]");

    assert_eq!(errors("fn f(x) {}"), vec![ParseErrorKind::MissingParamType]);
    assert_eq!(
        errors("fn f(comptime mut x: int) {}"),
        vec![ParseErrorKind::ComptimeMutParam]
    );
    assert_eq!(
        errors("fn f(comptime .{ a, mut b }: P) {}"),
        vec![ParseErrorKind::ComptimeMutParam]
    );
    assert_eq!(errors("fn f() -> int {}"), vec![ParseErrorKind::ArrowReturnType]);
}

#[test]
fn generic_params_split_closing_angles() {
    let parsed =
        parse_ok("fn apply<F: type(fn(int): int)>(f: F, x: int): int { f(x) } impl<T: List(List(T))> X for Y {}");
    let ItemKind::Fn(decl) = &parsed.item(0).kind else { panic!() };
    assert_eq!(parsed.printer().generics(decl.generics), "F: (type (fn (int) int))");
    let parsed = parse_ok("fn f<N: int>() {} fn g<A, B: List(A)>() {}");
    assert_eq!(parsed.out.ast.root.len(), 2);
}

#[test]
fn structs_and_unions() {
    let parsed = parse_ok(
        "/// A grid.\nstruct Grid(T: type, W: int, H: int) where T is type(Copy) {\n    /// Cells.\n    pub cells: [T; W * H],\n}\n\
         struct P { int, int }\n\
         union State { running: struct { timer: float }, idle }\n\
         union(u8) Key { Up = 1, Down, /// Left.\n Left }\n\
         union Color { Red, Green, Blue }",
    );
    let p = parsed.printer();
    let grid = parsed.item(0);
    assert_eq!(grid.docs.len(), 1);
    let ItemKind::Struct(decl) = &grid.kind else { panic!() };
    assert_eq!(p.generics(decl.params), "T: type, W: int, H: int");
    assert_eq!(p.preds(decl.preds), "(is T (type Copy))");
    assert_eq!(p.fields(parsed.out.ast.list(decl.fields)), "pub cells: [T; (* W H)]");
    assert_eq!(parsed.out.ast.list(decl.fields)[0].docs.len(), 1);
    let ItemKind::Struct(tuple) = &parsed.item(1).kind else { panic!() };
    assert_eq!(p.fields(parsed.out.ast.list(tuple.fields)), "int, int");
    let ItemKind::Union(state) = &parsed.item(2).kind else { panic!() };
    assert_eq!(
        p.fields(parsed.out.ast.list(state.fields)),
        "running: (struct {timer: float}), idle"
    );
    let ItemKind::Union(key) = &parsed.item(3).kind else { panic!() };
    assert_eq!(p.opt(key.backing), "u8");
    assert_eq!(p.fields(parsed.out.ast.list(key.fields)), "Up = 1, Down, Left");
    assert_eq!(parsed.out.ast.list(key.fields)[2].docs.len(), 1);
    let ItemKind::Union(color) = &parsed.item(4).kind else { panic!() };
    assert_eq!(color.backing, None);

    assert_eq!(errors("struct S { a: int, int }"), vec![ParseErrorKind::MixedFields]);
    assert!(errors("union U { int }").is_empty());
    assert_eq!(errors("union U { *T }"), vec![ParseErrorKind::UnnamedUnionField]);
}

// rule: 7.5.8
#[test]
fn comptime_blocks_on_their_own() {
    let parsed = parse_ok(
        "comptime { f(); }
         struct Ring(N: usize) { comptime { a }, items: [u8; N], comptime { b } comptime { c }, last: u8 }
         union(u8) Key { up, comptime { a } down, _ }
         struct P { int, comptime { a } int }
         mod m { comptime {} }",
    );
    let p = parsed.printer();
    let ItemKind::Comptime(own) = &parsed.item(0).kind else { panic!() };
    assert_eq!(p.expr(own.block), "{(call f);}");
    let body = |index: usize| {
        let (ItemKind::Struct(decl) | ItemKind::Union(decl)) = &parsed.item(index).kind else { panic!() };
        let blocks = parsed.out.ast.list(decl.blocks).iter().map(|&block| p.expr(block));
        let fields = p.fields(parsed.out.ast.list(decl.fields));
        (fields, blocks.collect::<Vec<_>>().join(" "), decl.open)
    };
    assert_eq!(
        body(1),
        ("items: [u8; N], last: u8".to_string(), "{a} {b} {c}".to_string(), false)
    );
    assert_eq!(body(2), ("up, down".to_string(), "{a}".to_string(), true));
    assert_eq!(body(3), ("int, int".to_string(), "{a}".to_string(), false));

    let expected = |expected, found| vec![ParseErrorKind::Expected { expected, found }];
    assert_eq!(errors("pub comptime {}"), [ParseErrorKind::BlockMarks]);
    assert_eq!(
        errors("#[inline(always)] comptime {} fn f() {}"),
        [ParseErrorKind::BlockMarks]
    );
    assert_eq!(
        errors("/// Nothing.\ncomptime {}"),
        [ParseErrorKind::MisplacedDocComment]
    );
    assert_eq!(
        errors("struct S { /// Nothing.\n comptime {}, a: u8 }"),
        [ParseErrorKind::MisplacedDocComment]
    );
    assert_eq!(
        errors("fn f(x: struct { a: u8, comptime {} }) {}"),
        [ParseErrorKind::BlockInAnonymous]
    );
    assert_eq!(
        errors("trait T { comptime {} }"),
        expected("`fn` or `const`", tt![comptime])
    );
    assert_eq!(
        errors("impl T { comptime {} }"),
        expected("`fn` or `const`", tt![comptime])
    );
    assert_eq!(
        errors("extern \"C\" { comptime {} }"),
        expected("`fn` or `static`", tt![comptime])
    );
}

#[test]
fn traits_and_impls() {
    let parsed = parse_ok(
        "trait Ord is type(Eq) {\n    fn cmp(a: &Self, b: &Self): Ordering;\n    const Output: type(Copy) = int;\n    const MAX: Self;\n    fn twice(a: Self): Self { a }\n}\n\
         impl Ord for Vec2 { fn cmp(a: &Self, b: &Self): Ordering { Ordering::Eq } }\n\
         impl<T, W, H> Grid(T, W, H) { pub const N = 1; }\n\
         impl<T> Show for List(T) where T is type(Show) {}\n\
         trait Add(Rhs: type) { fn add(a: Self, b: Rhs): Self; }",
    );
    let p = parsed.printer();
    let ItemKind::Trait(ord) = &parsed.item(0).kind else { panic!() };
    assert_eq!(p.opt(ord.supers), "(type Eq)");
    assert_eq!(ord.items.len(), 4);
    let ItemKind::Impl(trait_impl) = &parsed.item(1).kind else { panic!() };
    assert_eq!(p.opt(trait_impl.trait_ref), "Ord");
    assert_eq!(p.expr(trait_impl.self_ty), "Vec2");
    let ItemKind::Impl(inherent) = &parsed.item(2).kind else { panic!() };
    assert_eq!(inherent.trait_ref, None);
    assert_eq!(inherent.generics.len(), 3);
    assert_eq!(p.expr(inherent.self_ty), "(call Grid T W H)");
    assert_eq!(
        parsed.out.ast[parsed.out.ast.list(inherent.items)[0]].vis,
        Visibility::Pub
    );
    let ItemKind::Impl(show) = &parsed.item(3).kind else { panic!() };
    assert_eq!(p.expr(show.self_ty), "(call List T)");
    assert_eq!(p.preds(show.preds), "(is T (type Show))");
    let ItemKind::Trait(add) = &parsed.item(4).kind else { panic!() };
    assert_eq!(add.params.len(), 1);

    assert_eq!(
        errors("trait T { struct S {} }"),
        vec![ParseErrorKind::Expected { expected: "`fn` or `const`", found: tt![struct] }]
    );
}

#[test]
fn module_level_items() {
    let parsed = parse_ok(
        "const GRAVITY: f32 = 9.81;\nconst Num = type(Add, Sub, Mul);\nconst COUNTER: int = 0;\nconst NAME = \"x\";\n\
         use engine::math::Vec2 as V2;\nuse a::{b, c as d, e::{f}};\nmod physics {}\nmod util { fn helper() {} }\n\
        #[intrinsic(vec_push, 2, \"s\")]\nfn push(v: &mut List(T), x: T);\n#[builtin]\nfn draw(x: f32);\n#[a, b] #[c]\npub fn many() {}",
    );
    let p = parsed.printer();
    let ItemKind::Const(gravity) = &parsed.item(0).kind else { panic!() };
    assert_eq!(p.opt(gravity.ty), "f32");
    let ItemKind::Const(counter) = &parsed.item(2).kind else { panic!() };
    assert_eq!(p.opt(counter.ty), "int");
    let ItemKind::Const(name) = &parsed.item(3).kind else { panic!() };
    assert_eq!(name.ty, None);
    let ItemKind::Use(single) = &parsed.item(4).kind else { panic!() };
    let path: Vec<&str> = parsed
        .out
        .ast
        .list(single.path)
        .iter()
        .map(|i| parsed.name(*i))
        .collect();
    assert_eq!(path, vec!["engine", "math", "Vec2"]);
    let UseKind::Single { alias: Some(alias) } = single.kind else { panic!() };
    assert_eq!(parsed.name(alias), "V2");
    let ItemKind::Use(group) = &parsed.item(5).kind else { panic!() };
    let UseKind::Group(trees) = &group.kind else { panic!() };
    assert_eq!(trees.len(), 3);
    assert!(matches!(&parsed.out.ast.list(*trees)[2].kind, UseKind::Group(inner) if inner.len() == 1));
    let ItemKind::Mod(physics) = &parsed.item(6).kind else { panic!() };
    assert!(physics.items.is_empty());
    let ItemKind::Mod(util) = &parsed.item(7).kind else { panic!() };
    assert_eq!(util.items.len(), 1);
    let push = parsed.item(8);
    assert_eq!(parsed.name(parsed.out.ast.list(push.attrs)[0].name), "intrinsic");
    let args = parsed.out.ast.list(parsed.out.ast.list(push.attrs)[0].args);
    assert_eq!(args.len(), 3);
    assert!(matches!(args[0], AttrArg::Name { name, arg: None } if parsed.name(name) == "vec_push"));
    assert!(matches!(args[1], AttrArg::Lit { lit: Lit::Int(2), .. }));
    assert!(matches!(args[2], AttrArg::Lit { lit: Lit::Str(_), .. }));
    let draw = parsed.item(9);
    assert_eq!(parsed.name(parsed.out.ast.list(draw.attrs)[0].name), "builtin");
    let ItemKind::Fn(draw_decl) = &draw.kind else { panic!() };
    assert!(draw_decl.body.is_none());
    let many = parsed.item(10);
    let attrs: Vec<&str> = parsed
        .out
        .ast
        .list(many.attrs)
        .iter()
        .map(|a| parsed.name(a.name))
        .collect();
    assert_eq!(attrs, vec!["a", "b", "c"]);
    assert_eq!(many.vis, Visibility::Pub);
    assert!(parsed.out.ast.list(draw.attrs)[0].args.is_empty());
    assert_eq!(
        errors("#[intrinsic(-1)] fn f();"),
        vec![ParseErrorKind::Expected { expected: "attribute argument", found: tt![-] }]
    );
    assert_eq!(errors("x := 1;"), vec![ParseErrorKind::DeclAtModuleLevel]);
    assert_eq!(errors("mut X := 0;"), vec![ParseErrorKind::DeclAtModuleLevel]);
}

#[test]
fn doc_comments() {
    let parsed = parse_ok("/// One.\n/// Two.\n#[builtin]\n/// Three.\npub fn s();");
    assert_eq!(parsed.item(0).docs.len(), 3);
    assert_eq!(
        errors("fn f() { /// Not an item.\n x := 1; }"),
        vec![ParseErrorKind::MisplacedDocComment]
    );
    assert_eq!(
        errors("fn f() {}\n/// Trailing."),
        vec![ParseErrorKind::MisplacedDocComment]
    );
    assert_eq!(
        errors("const X = /// inside\n 1;"),
        vec![ParseErrorKind::MisplacedDocComment]
    );
    assert!(errors("fn f() { /// Inner item.\n fn g() {} }").is_empty());
}

#[test]
fn error_recovery() {
    assert_eq!(expr_errors("()"), vec![ParseErrorKind::UnitValue]);
    assert_eq!(expr_errors("_"), vec![ParseErrorKind::UnderscoreExpr]);
    assert_eq!(expr_errors("t.99999999999"), vec![ParseErrorKind::InvalidFieldIndex]);
    let parsed = parse_src("fn a() { x := ; } fn b() {} struct S { a: } fn c() {}");
    assert_eq!(parsed.out.ast.root.len(), 4);
    assert_eq!(
        parsed.errors(),
        vec![
            ParseErrorKind::Expected { expected: "expression", found: tt![;] },
            ParseErrorKind::Expected { expected: "expression", found: tt!['}'] },
        ]
    );
    let parsed = parse_src("garbage here fn ok() {}");
    assert_eq!(parsed.out.ast.root.len(), 1);
    assert_eq!(
        parsed.errors(),
        vec![ParseErrorKind::Expected { expected: "item", found: tt![ident] }]
    );
    let parsed = parse_src("fn f() { a b; c }");
    assert_eq!(parsed.errors().len(), 1);
    let parsed = parse_src("}}} fn f() {}");
    assert_eq!(parsed.out.ast.root.len(), 1);
}

#[test]
fn lexer_errors_become_error_nodes() {
    let src = "const X = 0b12;";
    let mut interner = Interner::new();
    let lexed = tokenize(src, &mut interner).unwrap();
    let out = parse(src, lexed, &mut interner);
    assert!(out.errors.is_empty());
    let ItemKind::Const(decl) = &out.ast[out.ast.list(out.ast.root)[0]].kind else { panic!() };
    assert_eq!(out.ast[decl.value.unwrap()].kind, ExprKind::Error);
}

#[test]
fn constants_with_parameters() {
    let parsed = parse_ok("const Map(K: type, V: type): type = HashMap(K, V, Fx);\nconst N: int = 1;");
    let p = parsed.printer();
    let ItemKind::Const(map) = &parsed.item(0).kind else { panic!() };
    assert_eq!(p.generics(map.params), "K: type, V: type");
    assert_eq!(p.opt(map.ty), "type");
    let ItemKind::Const(plain) = &parsed.item(1).kind else { panic!() };
    assert!(plain.params.is_empty());
}

#[test]
fn spans() {
    let src = "const X = a + b * c;";
    let parsed = parse_ok(src);
    let ItemKind::Const(decl) = &parsed.item(0).kind else { panic!() };
    let value = decl.value.unwrap();
    assert_eq!(parsed.out.ast[value].span.text(src), "a + b * c");
    let ExprKind::Binary { rhs, .. } = parsed.out.ast[value].kind else { panic!() };
    assert_eq!(parsed.out.ast[rhs].span.text(src), "b * c");
    assert_eq!(parsed.item(0).span.text(src), src);
    let src = "const Y = f<int>(x);";
    let parsed = parse_ok(src);
    let ItemKind::Const(decl) = &parsed.item(0).kind else { panic!() };
    assert_eq!(parsed.out.ast[decl.value.unwrap()].span.text(src), "f<int>(x)");
}

#[test]
fn syntax_doc_program() {
    parse_ok(
        r#"
/// Doc comment for the next item.
pub fn clamp<T: type(Ord)>(x: T, lo: T, hi: T): T
where T is type(Copy)
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

struct Vec2 { pub x: f32, pub y: f32 }
struct Grid(T: type, W: int, H: int) { cells: [T; W * H] }

union State {
    running: struct { timer: float },
    idle,
}

union Color { Red, Green, Blue }
union(u8) Key { Up = 1, Down, Left, Right }

trait Ord is type(Eq) {
    fn cmp(a: &Self, b: &Self): Ordering;
    const Output: type(Copy) = int;
    const MAX: Self;
}

impl Ord for Vec2 { fn cmp(a: &Self, b: &Self): Ordering { .Eq } }
impl<T, W, H> Grid(T, W, H) { fn len(g: &Self): int { W * H } }

const GRAVITY: f32 = 9.81;
const Num = type(Add, Sub, Mul);

use engine::math::Vec2 as V2;
mod physics {}
mod util { fn helper() {} }

union Load { ok: List(u8), not_found, denied: int }
fn load(path: &str): Load { .{ not_found } }

fn max<T: type(Ord)>(a: T, b: T): T { if a.cmp(&b) == .Less { b } else { a } }
fn zeros(comptime N: int): [f32; N] { [0.0 ** N] }
struct Matrix(R: int, C: int) { data: [f32; R * C] }
fn mul<R: int, K: int, C: int>(a: &Matrix(R, K), b: &Matrix(K, C)): Matrix(R, C) { make() }
fn Pair(T: type): type { struct { a: T, b: T } }
fn apply<F: type(fn(int): int)>(f: F, x: int): int { f(x) }
fn divmod(a: int, b: int): struct { int, int } { .{ a / b, a % b } }
fn concat<T, N: int, M: int>(a: [T; N], b: [T; M]): [T; N + M] { a ++ b }

struct Token { id: int }
impl Move for Token {}
fn close(f: File): ?Error { .none }
#[builtin] fn draw(x: f32);
#[intrinsic(vec_push)] fn push(v: &mut List(T), x: T);

fn main() {
    header: [u8; 4] = [0x7F, 'E' as u8, 'L' as u8, 'F' as u8];
    packet := header ++ payload ++ [0 ** 2];
    max(3, 4);
    max<f32>(1.0, 2.0);
    zeros(8);
    p: Vec2 = .{ x: 1.0, y: 2.0 };
    c: Color = .Red;
    s: State = .{ idle };
    e := @alloc(Vec2 { x: 0.0, y: 0.0 });
    q := Vec2 { x: 1.0, y };
    match e.state {
        .{ running } if running.timer < 0.0 => e.state = .{ idle },
        .{ running: r } => e.state = .{ running: .{ timer: r.timer - dt } },
        State { idle } => {},
    }
    match @take(e.state) {
        .{ chasing } => follow(e, chasing),
        _ => {},
    }
    match opt {
        v! => consume(v),
        .none => {},
    }
    if v! := find(id) { use_it(v); } else { fail(); }
    while mut item! := queue.pop() { handle(item); }
    bytes := try load(path);
    bytes := load(path) catch |e| fallback(e);
    bytes := load(path) catch empty();
    value := opt or return;
    mapped := opt?.field;
    scale := 2.0;
    f := |x: f32| x * scale;
    g := |a: int, b: int|: int { a + b };
    t := divmod(7, 2);
    q2 := t.0;
    .{ quot, rem } := t;
    comptime if T is type(Copy) { copy(x); } else { move_it(x); }
    comptime { setup(); }
    comptime for f in @type_info(T).struct_type.fields {
        out.write(f.name);
    }
    outer: for row in rows {
        for cell in row {
            if cell.skip { continue :outer; }
            if cell.found { break :outer cell; }
        }
    }
    loop { if done { break result; } }
    mut shapes: List(&mut any(Draw)) = List::new();
    shapes.push(@alloc(Circle { r: 1.0 }));
    for s in &shapes { s.draw(); }
    mut handlers: List(&mut any(fn(&Event): void)) = List::new();
    handlers.push(@alloc(|e: &Event| log(e)));
    unsafe {
        p: *mut u8 = raw_addr();
    }
    x := (x.f)(args);
    if x & MASK == 0 { clear(); }
    r := &mut v[0];
    found: ?&Circle = shape.cast(Circle);
    @swap(&mut a, &mut b);
}
"#,
    );
}

#[test]
fn every_prefix_of_a_program_terminates() {
    let src = "#[intrinsic(s, 1)] pub struct S(T: type) where T is type { a: [T; 3], }\n\
               fn f<T: type(Ord)>(x: T, |y: int|: int { y }): T { match x { .{ a, .. }! | v! if a < b => { x?.y.0 } _ => @alloc(S { a }) catch |e| try g<int>(e) } }\n\
               impl<T> Ord for List(T) { const N: int = 1; } use a::{b, c as d}; trait Q is type(Eq) { fn q(a: &Self): Self; }\n\
               fn h() { outer: for i in 0..=n { while v! := q.pop() { break :outer v; } } .{ x, y } := p; mut z := |a| a ++ [1 ** 2]; }";
    for end in 0..=src.len() {
        if !src.is_char_boundary(end) {
            continue;
        }
        let prefix = &src[..end];
        let mut interner = Interner::new();
        let lexed = tokenize(prefix, &mut interner).unwrap();
        let _ = parse(prefix, lexed, &mut interner);
    }
}

#[test]
fn visibility_and_path_roots() {
    let parsed = parse_ok(
        "pub fn a() {}\npub(super) fn b() {}\npub(package) struct C { pub(super) x: int, pub(package) y: int, z: int }\nfn d() {}",
    );
    let vis: Vec<Visibility> = (0..4).map(|i| parsed.item(i).vis).collect();
    assert_eq!(
        vis,
        [
            Visibility::Pub,
            Visibility::PubSuper,
            Visibility::PubPackage,
            Visibility::Private
        ]
    );
    let ItemKind::Struct(c) = &parsed.item(2).kind else { panic!() };
    let fields: Vec<Visibility> = parsed.out.ast.list(c.fields).iter().map(|f| f.vis).collect();
    assert_eq!(
        fields,
        [Visibility::PubSuper, Visibility::PubPackage, Visibility::Private]
    );
    // `package` and `super` start paths, as names spelled as the keyword.
    assert_eq!(expr("package::physics::step"), "(:: (:: package physics) step)");
    assert_eq!(expr("super::super::Vec2"), "(:: (:: super super) Vec2)");
    let parsed = parse_ok("use package::physics::{step, Body as B};\nuse super::super::x;");
    let ItemKind::Use(first) = &parsed.item(0).kind else { panic!() };
    let head: Vec<&str> = parsed
        .out
        .ast
        .list(first.path)
        .iter()
        .map(|i| parsed.name(*i))
        .collect();
    assert_eq!(head, ["package", "physics"]);
    let ItemKind::Use(second) = &parsed.item(1).kind else { panic!() };
    let path: Vec<&str> = parsed
        .out
        .ast
        .list(second.path)
        .iter()
        .map(|i| parsed.name(*i))
        .collect();
    assert_eq!(path, ["super", "super", "x"]);
    // A `(` after `pub` that is not a visibility starts what follows.
    let parsed = parse_ok("struct T { pub (int) }");
    let ItemKind::Struct(t) = &parsed.item(0).kind else { panic!() };
    assert_eq!(parsed.out.ast.list(t.fields)[0].vis, Visibility::Pub);
    // Modules come from files, so `mod name;` is gone.
    assert_eq!(errors("mod physics;"), [ParseErrorKind::ModWithoutBody]);
}

/// The calls in `src`, each with what it stands as.
fn calls(src: &str) -> Vec<String> {
    let parsed = parse_ok(src);
    let ast = &parsed.out.ast;
    let shown = ast.calls.iter().map(|own| {
        let text = &src[ast[own.call].span.range()];
        match own.stands {
            Stands::Expr => format!("{text} expr"),
            Stands::Pattern => format!("{text} pattern"),
            Stands::Stmt { end } => format!("{text} stmt {:?}", &src[ast[own.call].span.end as usize..end as usize]),
            Stands::Alone { end } => format!("{text} alone {:?}", &src[ast[own.call].span.end as usize..end as usize]),
            Stands::Above(item) => {
                let text = &src[ast[item].span.range()];
                format!("above {}", text.split(' ').rev().take(2).collect::<Vec<_>>().join(" "))
            }
        }
    });
    shown.collect()
}

// rule: 7.10.4, 7.10.12, 7.10.13
#[test]
fn macro_calls_stand_in_every_place() {
    assert_eq!(calls("@a(1) ;"), ["@a(1) alone \" ;\""]);
    assert_eq!(calls("@m::a(1) { x, ( ) } ;"), ["@m::a(1) { x, ( ) } alone \" ;\""]);
    assert_eq!(calls("@a() @b { } pub struct S {}"), ["above {} S", "above {} S"]);
    assert_eq!(calls("/// Doc.\n#[inline] @a() [[x]] fn f() {}"), ["above {} f()"]);
    assert_eq!(
        calls("impl T { @a(); @b() fn f() {} }"),
        ["@a() alone \";\"", "above {} f()"]
    );
    assert_eq!(
        calls("trait T { @a(); @b() fn f(); }"),
        ["@a() alone \";\"", "above f(); fn"]
    );
    assert_eq!(
        calls("fn f(): @t() { @a(1); x := @b(@c()); @d() struct S {} match x { @p() => 1, _ => @e { 2 } } }"),
        [
            "@t() expr",
            "@a(1) stmt \";\"",
            "@c() expr",
            "@b(@c()) expr",
            "above {} S",
            "@p() pattern",
            "@e { 2 } expr"
        ]
    );
    // Part of a larger value, and the value of a block
    assert_eq!(calls("fn f() { @a().b(); @c() }"), ["@a() expr", "@c() expr"]);
    assert_eq!(calls("fn f() { @p(1) := x; }"), ["@p(1) pattern"]);
    // A `{` that opens a body is no source.
    assert_eq!(calls("fn f() { if @a() { } }"), ["@a() expr"]);

    let body_errors = |src: &str| errors(&format!("fn f() {{ {src} }}"));
    let wrong = |expected, found| ParseErrorKind::Expected { expected, found };
    assert_eq!(body_errors("@a { (] };")[0], wrong("`)`", tt![']']));
    assert_eq!(body_errors("x = $y;"), [ParseErrorKind::InsertOutsideQuote]);
    assert_eq!(errors("@a() ").len(), 1);
}

// rule: 7.10.6
#[test]
fn quotes_become_calls() {
    let quote = |inner: &str, scope: &str| {
        let core = |name: &str, arg: &str| format!("(call (:: (:: (:: core# macros) Quote) {name}) {arg})");
        let end = if inner.is_empty() { "" } else { " " };
        format!(
            "{{(decl scope# = {}) (decl mut quote# = {}) {inner}{end}(call (. quote# tokens))}}",
            core("scope", scope),
            core("new", "scope#")
        )
    };
    let text = |from: usize, to: usize| format!("(call (. quote# text) {from} {to});");
    let put = |what: &str, from: usize, to: usize| format!("(call (. quote# put) {what} {from} {to});");
    let src = |src: &str| expr(src);
    let at = |src: &str, what: &str| "const X = ".len() + src.find(what).unwrap();
    assert_eq!(src("quote { }"), quote("", "0"));
    let own = "quote { a $b }";
    assert_eq!(
        src(own),
        quote(
            &format!(
                "{} {}",
                text(at(own, " a"), at(own, "a") + 1),
                put("b", at(own, "$b"), at(own, "$b") + 2)
            ),
            "0"
        )
    );
    let own = "quote { $(quote { x }) }";
    let inner = quote(&text(at(own, " x"), at(own, "x") + 1), "scope#");
    assert_eq!(src(own), quote(&put(&inner, at(own, "$"), at(own, ") }") + 1), "0"));
    let own = "quote { $for i in s { a, } $if c { b } $else { d } }";
    let one = |what: &str, len: usize| text(at(own, what), at(own, what) + len);
    assert_eq!(
        src(own),
        quote(
            &format!(
                "(for i s {{{}}}); (if c {{{}}} {{{}}});",
                one(" a,", 3),
                one(" b }", 2),
                one(" d }", 2)
            ),
            "0"
        )
    );
    // What is said of a declaration goes with it, also where a `$` is next.
    let own = "quote { /// doc\n $vis }";
    let doc = text(at(own, " /"), at(own, "c\n") + 1);
    assert_eq!(
        src(own),
        quote(&format!("{doc} {}", put("vis", at(own, "$"), at(own, "$") + 4)), "0")
    );
    let errors = |src: &str| errors(&format!("fn f() {{ {src}; }}"));
    assert_eq!(errors("quote { $1 }"), [ParseErrorKind::ExpectedInsert]);
    let wrong = |expected, found| ParseErrorKind::Expected { expected, found };
    assert_eq!(errors("quote { ( }")[0], wrong("`)`", tt!['}']));
    // The name is one as any other where it is no quote.
    assert_eq!(expr("quote + 1"), "(+ quote 1)");
}

/// `src`, where `«` and `»` are around what one group holds, and what is wrong with it.
fn grouped(src: &str, holds: Holds) -> (String, Vec<ParseErrorKind>) {
    let src = format!("fn f() {{ {src} }}");
    let mut interner = Interner::new();
    let (mut lexed, mut text) = (LexOutput::default(), String::new());
    let (mut groups, mut open): (Vec<Group>, Vec<u32>) = (Vec::new(), Vec::new());
    for part in src.split_inclusive(['«', '»']) {
        let own = part.trim_end_matches(['«', '»']);
        let by = text.len() as u32;
        let read = tokenize(own, &mut interner).unwrap();
        let moved = |span: Span| Span::new(span.start + by, span.end + by);
        let tokens = read.tokens.iter().filter(|token| token.kind != tt![eof]);
        lexed
            .tokens
            .extend(tokens.map(|token| Token { kind: token.kind, span: moved(token.span) }));
        lexed.literals.extend(read.literals.iter().map(|own| {
            let start = own.start + by;
            crate::lexer::Literal { start, ..*own }
        }));
        text.push_str(own);
        let at = lexed.tokens.len() as u32;
        match part.chars().next_back() {
            Some('«') => open.push(at),
            Some('»') => groups.push(Group { start: open.pop().unwrap(), end: at, holds }),
            _ => {}
        }
    }
    let end = text.len() as u32;
    lexed.tokens.push(Token { kind: tt![eof], span: Span::new(end, end) });
    let out = parse_grouped(&text, lexed, groups, &mut interner);
    let errors = out.errors.iter().map(|error| error.kind).collect();
    let printer = Printer { ast: &out.ast, interner: &interner };
    let ItemKind::Fn(decl) = &out.ast[out.ast.list(out.ast.root)[0]].kind else { panic!() };
    (printer.block(decl.body.as_ref().unwrap()), errors)
}

// rule: 7.10.7
#[test]
fn a_group_stays_one_expression() {
    for (src, wanted) in [
        ("«a + 1» * 3", "(* (+ a 1) 3)"),
        ("-«a + 1»", "(- (+ a 1))"),
        ("««a + 1» * 2» * 3", "(* (* (+ a 1) 2) 3)"),
        ("«a or b» and c", "(and (or a b) c)"),
        ("«not a» == b", "(== (not a) b)"),
        ("«-1».abs()", "(call (. (- 1) abs))"),
        ("«|x| x + 1»(2)", "(call (|x| (+ x 1)) 2)"),
        ("«List(u8)»::new()", "(call (:: (call List u8) new))"),
        ("«if a { 1 } else { 2 }» * 3", "(* (if a {1} {2}) 3)"),
        ("f(«a < b», «c > d»)", "(call f (< a b) (> c d))"),
        // Statements that look like one expression are not one where statements are.
        ("«{ f(); } .none»", "{(call f);} .none"),
        // Nothing sees one where no expression could start.
        ("x «- 1»", "(- x 1)"),
        ("«f»«(1)»", "(call f 1)"),
    ] {
        assert_eq!(grouped(src, Holds::Expr), (format!("{{{wanted}}}"), vec![]), "{src}");
    }
    let end = "the end of what the macro gives";
    let left = |found| vec![ParseErrorKind::Expected { expected: end, found }];
    assert_eq!(
        grouped("«a b» * 3", Holds::Expr),
        ("{(* a 3)}".to_string(), left(tt![ident]))
    );
    assert_eq!(
        grouped("«a := 1; b(a)»", Holds::List),
        ("{(decl a = 1) (call b a);}".to_string(), vec![])
    );
    assert_eq!(grouped("match x { «a | b» if c => 1 }", Holds::Pattern).1, []);
    assert_eq!(grouped("match x { «a if c» => 1 }", Holds::Pattern).1, left(tt![if]));
}

#[test]
fn concat_assign_is_reported() {
    assert_eq!(errors("fn f() { a ++= b; }"), vec![ParseErrorKind::ConcatAssign]);
}

// rule: 3.4.2, 3.5.14, 5.10.2
#[test]
fn sets_and_open_ranges() {
    assert_eq!(expr("u8 is 1..5 | 7 | 9.."), "(is u8 (.. 1 5) | 7 | (.. 9 _))");
    assert_eq!(expr("i8 is -9.. | -(3)"), "(is i8 (.. (- 9) _) | (- (paren 3)))");
    assert_eq!(
        expr("u8 is ..=N + 1 | (2 | 4)"),
        "(is u8 (..= _ (+ N 1)) | (paren (| 2 4)))"
    );
    assert_eq!(expr("T is type(Copy)"), "(is T (type Copy))");
    assert_eq!(
        errors("fn f(a: u8 is .., b: u8 is 1..=) {}"),
        [
            ParseErrorKind::RangeWithoutBounds,
            ParseErrorKind::InclusiveRangeWithoutEnd
        ]
    );
    assert_eq!(
        errors("fn f() { match x { ..5 => {}, 7.. if a => {}, ..=6 | 6.. => {} } }"),
        []
    );
    assert_eq!(
        errors("fn f() { match x { [..5, 7.., ..rest] => {}, [..=N, ..] => {}, .{ a: ..5, .. } => {} } }"),
        []
    );
    assert_eq!(errors("fn f() { if ..5 := x { } if 5.. := x { } }"), []);
    assert_eq!(
        errors("fn f() { match x { 1..= => {} } }"),
        [ParseErrorKind::InclusiveRangeWithoutEnd]
    );
}

// rule: 3.5.14, 9.14.4
#[test]
fn pattern_types_are_returned() {
    for src in [
        "fn f(): u32 is 1.. {}",
        "fn f<N: usize>(): usize is 0..N where N: usize {}",
        "trait T { fn f(): char is 'a'..='z' | '_'; }",
        "extern \"C\" { fn f(): u32 is 1..; }",
        "const F: fn(): u32 = ||: u32 is 1.. { 1 };",
        "fn f(g: fn(u32): (u32 is 1..)): ?(u32 is 1..) {}",
    ] {
        assert_eq!(errors(src), [], "{src}");
    }
    let (parsed, ItemKind::Fn(decl)) = item_kind("fn f(): u32 is 1..=N | 0 { S {} }") else { panic!() };
    assert_eq!(parsed.printer().opt(decl.ret), "(is u32 (..= 1 N) | 0)");
    assert!(decl.body.is_some());
    // What a function type gives ends before an operator.
    assert_eq!(expr("fn(): u32 is 1.."), "(is (fn () u32) (.. 1 _))");
}

#[test]
fn counted_ranges_are_not_patterns() {
    assert_eq!(
        errors("fn f() { match x { 0..+5 => {}, 1..+=2 => {} } }"),
        vec![ParseErrorKind::CountedRangePattern, ParseErrorKind::CountedRangePattern]
    );
}

#[test]
fn labels_go_only_on_loops() {
    assert_eq!(errors("fn f() { blk: { 1 } }"), vec![ParseErrorKind::LabelNotOnLoop]);
}

#[test]
fn there_is_no_postfix_question_mark() {
    assert_eq!(errors("fn f() { v := o?; }"), vec![ParseErrorKind::PostfixQuestion]);
}

// rule: 9.2.6
#[test]
fn let_else_takes_a_block_after_the_value() {
    assert_eq!(
        expr("{ v! := o else { return; }; v }"),
        "{(decl (! v) = o else {(return);}) v}"
    );
    assert_eq!(
        expr("{ mut .{ a } := (if c { x } else { y }) else { break; }; }"),
        "{(decl mut (pat . {a}) = (paren (if c {x} {y})) else {(break);})}"
    );
}

// rule: 9.2.6
#[test]
fn a_let_else_value_cannot_end_in_a_brace() {
    assert_eq!(
        errors("fn f() { v := if c { x } else { y } else { return; }; }"),
        vec![ParseErrorKind::DeclElseBrace]
    );
    assert_eq!(
        errors("fn f() { v := S { a: 1 } else { return; }; }"),
        vec![ParseErrorKind::DeclElseBrace]
    );
}

/// Renders the declaration of the one item in `src`.
fn item_kind(src: &str) -> (Parsed, ItemKind) {
    let parsed = parse_ok(src);
    let kind = parsed.item(0).kind;
    (parsed, kind)
}

// rule: 9.2.1, 3.5.12
#[test]
fn declarations() {
    assert_eq!(body("x := 1;"), "{(decl x = 1)}");
    assert_eq!(body("x: int;"), "{(decl x: int)}");
    assert_eq!(body("mut x: int = 1;"), "{(decl mut x: int = 1)}");
    assert_eq!(body("mut .{ a, b } := pair;"), "{(decl mut (pat . {a, b}) = pair)}");
    assert_eq!(body(".{ mut a, b } := pair;"), "{(decl (pat . {mut a, b}) = pair)}");
    assert_eq!(body(".{ a, b }: Pair = e;"), "{(decl (pat . {a, b}): Pair = e)}");
    assert_eq!(body("[a, b]: [int; 2] = e;"), "{(decl [a b]: [int; 2] = e)}");
    assert_eq!(body("Socket { fd } := x;"), "{(decl (pat Socket {fd}) = x)}");
    assert_eq!(body("a::B { c } := x;"), "{(decl (pat (:: a B) {c}) = x)}");
    assert_eq!(body("_ := e;"), "{(decl _ = e)}");
    assert_eq!(body("_: T = e;"), "{(decl _: T = e)}");
    assert_eq!(body(".A | .B := e;"), "{(decl (| .A .B) = e)}");
    assert_eq!(body("p: T = e else { return; };"), "{(decl p: T = e else {(return);})}");
    // What starts like a pattern and is not followed by `:` or `:=` is an
    // expression, read from its start.
    assert_eq!(
        body("x = 1; .{ a } == b; [a, b]; S { a }"),
        "{(= x 1); (== (lit . {a}) b); [a b]; (lit S {a})}"
    );
    assert_eq!(body("a: loop { break :a; }"), "{(loop :a {(break :a);})}");
    assert_eq!(
        errors("fn f() { mut .{ mut a, b } := p; }"),
        vec![ParseErrorKind::MutTwice]
    );
    assert_eq!(
        errors("fn f() { mut x = 1; }"),
        vec![ParseErrorKind::Expected { expected: "`:=` or `:`", found: tt![=] }]
    );
}

// rule: 9.11.1, 9.11.3, 3.5.12
#[test]
fn binding_conditions() {
    assert_eq!(body("if x { a }"), "{(if x {a})}");
    assert_eq!(body("if v! := opt { v }"), "{(if ((! v) := opt) {v})}");
    assert_eq!(body("if mut v! := opt { v }"), "{(if (mut (! v) := opt) {v})}");
    assert_eq!(
        body("if State { running } := s { running }"),
        "{(if ((pat State {running}) := s) {running})}"
    );
    assert_eq!(body("if ready { x }"), "{(if ready {x})}");
    assert_eq!(body("while [a, ..] := xs { a; }"), "{(while ([a ..] := xs) {a;})}");
}

// rule: 9.12.13, 9.12.14
#[test]
fn array_and_slice_patterns() {
    let pat = |src: &str| body(&format!("{src} := e;"));
    assert_eq!(pat("[a, b, c]"), "{(decl [a b c] = e)}");
    assert_eq!(pat("[]"), "{(decl [] = e)}");
    assert_eq!(pat("[first, ..]"), "{(decl [first ..] = e)}");
    assert_eq!(pat("[.., last]"), "{(decl [.. last] = e)}");
    assert_eq!(pat("[a, ..rest, z]"), "{(decl [a ..rest z] = e)}");
    assert_eq!(pat("[mut a, ..mut rest]"), "{(decl [mut a ..mut rest] = e)}");
    assert_eq!(
        pat("[[a, b], 0..9, .X | .Y]"),
        "{(decl [[a b] (.. 0 9) (| .X .Y)] = e)}"
    );
    assert_eq!(
        errors("fn f() { match x { [.., a, ..] => {} } }"),
        vec![ParseErrorKind::SecondRest]
    );
    assert_eq!(
        errors("fn f(comptime [a, ..mut r]: T) {}"),
        vec![ParseErrorKind::ComptimeMutParam]
    );
}

#[test]
fn patterns_through_package_and_super() {
    assert_eq!(
        body("match c { package::Color::Red => 1, super::MIN..=super::MAX => 2 }"),
        "{(match c ((:: (:: package Color) Red) => 1) ((..= (:: super MIN) (:: super MAX)) => 2))}"
    );
}

// rule: 13.5.2
#[test]
fn wrapping_and_saturating_arithmetic() {
    assert_eq!(expr("a +% b *% c"), "(+% a (*% b c))");
    assert_eq!(expr("a -| b +| c"), "(+| (-| a b) c)");
    assert_eq!(expr("a <<| b -% c"), "(<<| a (-% b c))");
    assert_eq!(expr("a *| b + c"), "(+ (*| a b) c)");
    for op in ["+%", "-%", "*%", "+|", "-|", "*|", "<<|"] {
        assert_eq!(expr(&format!("a {op}= b")), format!("({op}= a b)"));
    }
}

// rule: 10.8.1, 3.5.10
#[test]
fn origins_of_references() {
    assert_eq!(expr("&'o T"), "(& 'o T)");
    assert_eq!(expr("&mut 'o T"), "(&mut 'o T)");
    assert_eq!(expr("&'static str"), "(& 'static str)");
    assert_eq!(expr("&mut 'w.players Player"), "(&mut 'w.players Player)");
    assert_eq!(expr("&'w.items.0 [T]"), "(& 'w.items.0 [T])");
    assert_eq!(expr("&&'o T"), "(& (& 'o T))");
    assert_eq!(expr("&&mut 'x T"), "(& (&mut 'x T))");
    assert_eq!(expr("?&'x package::T"), "(? (& 'x (:: package T)))");
    assert_eq!(expr("&'x unsafe fn()"), "(& 'x (unsafe fn () _))");
    // Braces after a `&` are a block whose value is borrowed.
    assert_eq!(expr("&{ x }"), "(& {x})");
}

// rule: 3.3.1
#[test]
fn origins_as_arguments() {
    assert_eq!(expr("Iter(T, 'o)"), "(call Iter T 'o)");
    assert_eq!(expr("Split('w.a, 'w.b)"), "(call Split 'w.a 'w.b)");
    assert_eq!(expr("f<'a, T>(x)"), "(call f <'a T> x)");
    assert_eq!(expr("any(Display, 'o)"), "(call any Display 'o)");
    assert_eq!(expr("type(Debug, 'static)"), "(type Debug 'static)");
    assert_eq!(expr("f({ x })"), "(call f {x})");
}

// rule: 10.12.1, 10.12.2
#[test]
fn field_lists() {
    let param = |src: &str| {
        let (parsed, ItemKind::Fn(decl)) = item_kind(&format!("fn f(w: {src}) {{}}")) else { panic!() };
        parsed.printer().param(&parsed.out.ast.list(decl.params)[0])
    };
    assert_eq!(
        param("&mut World::{players, physics.bodies}"),
        "w: (&mut World) {players, physics.bodies}"
    );
    assert_eq!(param("&'o a::T(K)::{f, 0}"), "w: (& 'o (call (:: a T) K)) {f, 0}");
    assert_eq!(
        errors("fn f(w: &T::{}) {}"),
        vec![ParseErrorKind::Expected { expected: "field name", found: tt!['}'] }]
    );
    for src in [
        "fn f(w: T::{a}) {}",
        "fn f(w: ?&T::{a}) {}",
        "fn f() { x: &T::{a} = e; }",
        "struct S { a: &T::{a} }",
        "const X = |x: &T::{a}| x;",
        "const X = g(&T::{a});",
    ] {
        assert_eq!(errors(src), vec![ParseErrorKind::FieldListHere], "{src}");
    }
}

// rule: 5.7.5, 3.5.13
#[test]
fn result_types() {
    assert_eq!(expr("T!E"), "(!! T E)");
    assert_eq!(expr("&T!E"), "(!! (& T) E)");
    assert_eq!(expr("?T!&'static str"), "(!! (? T) (& 'static str))");
    assert_eq!(expr("(A!B)!C"), "(!! (paren (!! A B)) C)");
    assert_eq!(expr("x as T!E == y"), "(== (as x (!! T E)) y)");
    assert_eq!(
        expr("fn(A!B): void!union { x: X }"),
        "(fn ((!! A B)) (!! void (union {x: X})))"
    );
    let (parsed, ItemKind::Fn(decl)) = item_kind("fn f(): void!WriteError { g() }") else { panic!() };
    assert_eq!(parsed.printer().opt(decl.ret), "(!! void WriteError)");
    assert_eq!(expr_errors("A!B!C"), vec![ParseErrorKind::ChainedResult]);
    for src in ["f()?", "A?B"] {
        assert_eq!(expr_errors(src), vec![ParseErrorKind::PostfixQuestion], "{src}");
    }
    for src in ["x!", "f()!.a", "x! == y", "x! - 1", "x! | y", "xs[i!]", "T { a: x! }"] {
        assert_eq!(expr_errors(src), vec![ParseErrorKind::PostfixBang], "{src}");
    }
    assert_eq!(expr_errors("x!!"), vec![ParseErrorKind::PostfixBang; 2]);
    assert_eq!(
        errors("fn f() { x! = 1; if x! {} }"),
        vec![ParseErrorKind::PostfixBang; 2]
    );
    assert_eq!(
        errors("fn f() { g()?.b; h(a?); }"),
        vec![ParseErrorKind::PostfixQuestion]
    );
}

// rule: 10.20.7
#[test]
fn pointer_types() {
    assert_eq!(expr("*own T"), "(*own T)");
    assert_eq!(expr("?*own [T]"), "(? (*own [T]))");
    assert_eq!(expr("**own T"), "(* (*own T))");
    assert_eq!(expr("*mut *own T"), "(*mut (*own T))");
}

// rule: 6.1.6
#[test]
fn fixed_associated_constants_are_assignments() {
    assert_eq!(
        expr("type(Iterator(Item = int), ?Discard)"),
        "(type (call Iterator (= Item int)) (? Discard))"
    );
    assert_eq!(
        expr("some(Add(f32, Output = f32))"),
        "(call some (call Add f32 (= Output f32)))"
    );
}

// rule: 5.2.9, 6.5.5
#[test]
fn function_types_and_their_qualifiers() {
    assert_eq!(expr("fn(x: &Node): &'x Value"), "(fn (x: (& Node)) (& 'x Value))");
    assert_eq!(
        expr("unsafe extern \"C\" fn(*u8)"),
        "(unsafe extern \"C\" fn ((* u8)) _)"
    );
    assert_eq!(expr("type(mut fn(A, B): R)"), "(type (mut fn (A B) R))");
    assert_eq!(
        expr("any(move unsafe fn(), Send)"),
        "(call any (move unsafe fn () _) Send)"
    );
    // Only a bound says how it is called.
    assert_eq!(
        expr_errors("f(mut fn())")[0],
        ParseErrorKind::Expected { expected: "expression", found: tt![mut] }
    );
    assert_eq!(
        expr_errors("move fn()")[0],
        ParseErrorKind::Expected { expected: "`|`", found: tt![fn] }
    );
    assert_eq!(
        expr_errors("extern \"C\" unsafe fn()"),
        vec![ParseErrorKind::QualifierOrder]
    );
}

// rule: 3.1
#[test]
fn qualified_items() {
    for (src, quals) in [
        ("fn f();", ""),
        ("unsafe fn f();", "unsafe "),
        ("extern \"C\" fn f() {}", "extern \"C\" "),
        ("unsafe extern \"C\" fn f() {}", "unsafe extern \"C\" "),
    ] {
        let (parsed, ItemKind::Fn(decl)) = item_kind(src) else { panic!() };
        assert_eq!(parsed.printer().quals(decl.quals), quals, "{src}");
    }
    let (_, ItemKind::Trait(decl)) = item_kind("unsafe trait Send {}") else { panic!() };
    assert!(decl.is_unsafe);
    let (_, ItemKind::Impl(decl)) = item_kind("unsafe impl Send for S {}") else { panic!() };
    assert!(decl.is_unsafe);
    assert_eq!(
        errors("extern \"C\" impl K for S {}"),
        vec![ParseErrorKind::FnQualifier]
    );
    assert_eq!(
        errors("trait T { unsafe impl K for S {} }"),
        vec![ParseErrorKind::Expected { expected: "`fn` or `const`", found: tt![unsafe] }]
    );
    // In a block, a qualifier starts an item only before a named function.
    assert_eq!(
        body("unsafe { g() } unsafe fn h() {} unsafe fn()"),
        "{(unsafe {(call g)}) (item fn h) (unsafe fn () _)}"
    );
}

// rule: 3.1, 10.22.1
#[test]
fn foreign_items() {
    let (parsed, ItemKind::Foreign(block)) = item_kind(
        "#[link(\"z\")] extern \"C\" {\n/// Doc.\npub fn printf<'a>(fmt: &'a CStr, ...): c::int; fn f(a: u8,); static N: i32; }",
    ) else {
        panic!()
    };
    assert_eq!(parsed.name(block.abi), "C");
    let items: Vec<&Item> = parsed
        .out
        .ast
        .list(block.items)
        .iter()
        .map(|&id| &parsed.out.ast[id])
        .collect();
    assert_eq!((items[0].docs.len(), items[0].vis), (1, Visibility::Pub));
    let (ItemKind::Fn(printf), ItemKind::Fn(f)) = (&items[0].kind, &items[1].kind) else { panic!() };
    assert_eq!((printf.variadic, printf.params.len()), (true, 1));
    assert_eq!((f.variadic, f.params.len()), (false, 1));
    assert!(matches!(
        items[2].kind,
        ItemKind::Static(StaticDecl { value: None, .. })
    ));
    assert_eq!(
        body("extern struct Window; extern \"C\" { fn f(); } extern \"C\" fn()"),
        "{(item extern struct Window) (item extern) (extern \"C\" fn () _)}"
    );
    assert_eq!(
        errors("extern \"C\" { fn f() {} static N: i32 = 1; }"),
        vec![
            ParseErrorKind::ForeignDefined { what: "body" },
            ParseErrorKind::ForeignDefined { what: "value" }
        ]
    );
    assert_eq!(
        errors("extern \"C\" { struct S {} }"),
        vec![ParseErrorKind::Expected { expected: "`fn` or `static`", found: tt![struct] }]
    );
    assert_eq!(errors("fn f(a: u8, ...) {}"), vec![ParseErrorKind::VariadicHere]);
    assert_eq!(errors("static N: i32;"), vec![ParseErrorKind::StaticWithoutValue]);
}

// rule: 5.3.2, 5.8.1, 10.17.11
#[test]
fn structs_and_unions_with_qualifiers() {
    let shape = |src: &str| match item_kind(src) {
        (parsed, ItemKind::Struct(d)) => format!("struct {} {}", d.raw, parsed.printer().opt(d.backing)),
        (parsed, ItemKind::Union(d)) => format!("union {} {}", d.raw, parsed.printer().opt(d.backing)),
        _ => panic!("not a type"),
    };
    assert_eq!(shape("struct(u32) C { a: u32 }"), "struct false u32");
    assert_eq!(shape("union(u8) T { a, b }"), "union false u8");
    assert_eq!(shape("raw union W { a: u32 }"), "union true _");
    assert_eq!(errors("raw union(u8) W { a: u32 }"), vec![ParseErrorKind::RawUnionTag]);
    assert_eq!(
        body("struct(u8) P { a: u8 } raw union W { a: u8 } x"),
        "{(item struct P) (item union W) x}"
    );
}

// rule: 3.1.1, 5.3.8
#[test]
fn open_unions() {
    let open = |src: &str| {
        let (_, ItemKind::Union(decl)) = item_kind(src) else { panic!() };
        (decl.open, decl.fields.len())
    };
    assert_eq!(open("union(i32) VkResult { success = 0, not_ready = 1, _ }"), (true, 2));
    assert_eq!(open("union U { a, _, }"), (true, 1));
    assert_eq!(open("union U { a, b }"), (false, 2));
    assert_eq!(errors("union U { _, a }"), vec![ParseErrorKind::OpenNotLast]);
    for src in [
        "union U { a: f32, _ }",
        "raw union U { a: f32, _ }",
        "const T = union { a, _ };",
    ] {
        assert_eq!(errors(src), vec![ParseErrorKind::OpenUnion], "{src}");
    }
}

// rule: 5.8.2
#[test]
fn reserved_bits_are_named() {
    assert_eq!(
        errors("struct(u8) C { a: u4, _: u4 }"),
        vec![ParseErrorKind::UnderscoreField]
    );
    assert_eq!(errors("struct S { _: int }"), vec![ParseErrorKind::UnderscoreField]);
    assert!(errors("struct(u8) C { a: u4, reserved: u4 }").is_empty());
}

// rule: 10.9.1, 10.9.2, 10.9.4
#[test]
fn origin_parameters_and_bounds() {
    let (parsed, ItemKind::Fn(decl)) =
        item_kind("fn f<'a: 'b, 'b, T: type('a)>() where 'a: 'w.x, T::I: type('b), T::I: Num {}")
    else {
        panic!()
    };
    assert_eq!(parsed.printer().generics(decl.generics), "'a: 'b, 'b, T: (type 'a)");
    assert_eq!(
        parsed.printer().preds(decl.preds),
        "(: 'a 'w.x) (: (:: T I) (type 'b)) (: (:: T I) Num)"
    );
    let (parsed, ItemKind::Struct(decl)) = item_kind("struct Iter(T: type('o), 'o) { rest: &'o [T] }") else {
        panic!()
    };
    assert_eq!(parsed.printer().generics(decl.params), "T: (type 'o), 'o");
}

// rule: 3.1.2
#[test]
fn what_constants_may_leave_out() {
    assert!(errors("trait T { const N: int; const Item('o): type; }").is_empty());
    assert!(errors("impl T for S { const N: int = 1; const Item('o): type = &'o S; }").is_empty());
    assert!(errors("const Map(K: type): type = K;").is_empty());
    assert_eq!(errors("const N: int;"), vec![ParseErrorKind::ConstWithoutValue]);
    assert_eq!(
        errors("impl S { const N: int; }"),
        vec![ParseErrorKind::ConstWithoutValue]
    );
    assert_eq!(
        errors("const F(T: type) = T;"),
        vec![ParseErrorKind::ParamConstIncomplete]
    );
    assert_eq!(
        errors("trait T { const F(T: type): type; }"),
        vec![ParseErrorKind::ParamConstMember]
    );
    // Whether a function may end in `;` is for its attributes to say.
    assert!(errors("extern \"hex\" fn f(); extern \"C\" fn g(); #[intrinsic(h)] fn h();").is_empty());
}

// rule: 10.18.1
#[test]
fn statics() {
    let (parsed, ItemKind::Static(decl)) = item_kind("#[thread_local] static ALLOC: A = A { n: 0 };") else {
        panic!()
    };
    assert_eq!(parsed.printer().expr(decl.ty), "A");
    assert_eq!(parsed.printer().opt(decl.value), "(lit A {n: 0})");
    assert_eq!(body("static N: int = 1; N"), "{(item static N) N}");
}

// rule: 4.6.1
#[test]
fn module_attributes() {
    let parsed = parse_ok("#![a_module_attribute]\n#![a, b(x)]\n/// Doc.\nmod m { #![a_module_attribute] fn f() {} }");
    assert_eq!(parsed.out.ast.attrs.len(), 3);
    assert_eq!(
        parsed.name(parsed.out.ast.list(parsed.out.ast.attrs)[0].name),
        "a_module_attribute"
    );
    let ItemKind::Mod(m) = &parsed.item(0).kind else { panic!() };
    assert_eq!((m.attrs.len(), m.items.len()), (1, 1));
    assert_eq!(
        errors("fn f() {}\n#![a]\nfn g() {}"),
        vec![ParseErrorKind::MisplacedModuleAttrs]
    );
    assert_eq!(
        errors("/// Doc.\n#![a]\nfn g() {}"),
        vec![ParseErrorKind::MisplacedDocComment]
    );
}

// rule: 4.6.14
#[test]
fn attribute_arguments_are_expressions() {
    let parsed = parse_ok("#[repr(C, align(N * 2)), unsafe(link_section(\".text\"))] struct S { a: int }");
    let attrs = parsed.out.ast.list(parsed.item(0).attrs);
    assert_eq!((attrs[0].is_unsafe, attrs[1].is_unsafe), (false, true));
    let args = parsed.out.ast.list(attrs[0].args);
    assert!(matches!(args[0], AttrArg::Name { arg: None, .. }));
    let AttrArg::Name { arg: Some(align), .. } = args[1] else { panic!() };
    assert_eq!(parsed.printer().expr(align), "(* N 2)");
    assert!(matches!(
        parsed.out.ast.list(attrs[1].args)[0],
        AttrArg::Lit { lit: Lit::Str(_), .. }
    ));
}

// rule: 4.6.8
#[test]
fn user_attributes_need_what_they_annotate() {
    let (parsed, ItemKind::Fn(decl)) = item_kind("fn f([[a]] [[b]] x: int, [[c, d]]: [[int; 2]; 1], [[e]] [g]: T) {}")
    else {
        panic!()
    };
    let params: Vec<(usize, String)> = parsed
        .out
        .ast
        .list(decl.params)
        .iter()
        .map(|p| (p.user_attrs.len(), parsed.printer().param(p)))
        .collect();
    assert_eq!(
        params,
        [
            (2, "x: int".to_string()),
            (0, "[[c d]]: [[int; 2]; 1]".to_string()),
            (1, "[g]: T".to_string())
        ]
    );
    assert_eq!(
        body("[[a]] struct S {} [[a, b]] := x; [[1, 2]];"),
        "{(item struct S) (decl [[a b]] = x) [[1 2]];}"
    );
}

// rule: 4.6.11
#[test]
fn what_carries_no_user_attributes() {
    let refused = |what| vec![ParseErrorKind::UserAttrsHere { what }];
    assert_eq!(errors("[[a]] impl S {}"), refused("impls"));
    assert_eq!(errors("[[a]] use b::c;"), refused("`use` items"));
    assert_eq!(errors("[[a]] extern \"C\" { fn f(); }"), refused("`extern` blocks"));
    assert_eq!(errors("const F = |[[a]] x: int| x;"), refused("closure parameters"));
    assert_eq!(
        errors("fn f(x: struct { [[a]] y: int }) {}"),
        refused("fields of anonymous types")
    );
    assert_eq!(
        errors("extern \"C\" { [[a]] fn f([[b]] x: int); [[c]] static S: int; }"),
        vec![]
    );
}

// rule: 9.14.1
#[test]
fn moving_closures() {
    assert_eq!(expr("move |x| x"), "(move |x| x)");
    assert_eq!(expr("move || 0"), "(move || 0)");
    assert_eq!(
        body("xs.for_each(|e| world.score += e.points);"),
        "{(call (. xs for_each) (|e| (+= (. world score) (. e points))));}"
    );
    assert_eq!(
        expr_errors("move x"),
        vec![ParseErrorKind::Expected { expected: "`|`", found: tt![ident] }]
    );
}

// rule: 10.7.1
#[test]
fn deferred_statements() {
    assert_eq!(
        body("errdefer tx.rollback(); errdefer { a(); } errdefer |r| log(r); defer b();"),
        "{(errdefer (call (. tx rollback))) (errdefer {(call a);}) (errdefer |r| (call log r)) (defer (call b))}"
    );
}

// rule: 7.5.4
#[test]
fn comptime_loops_of_every_kind_are_block_like() {
    assert_eq!(
        body("comptime while a {} comptime loop {} comptime l: for x in xs {} b"),
        "{(comptime (while a {})) (comptime (loop {})) (comptime (for :l x xs {})) b}"
    );
}

// rule: 2.3.8
#[test]
fn number_suffixes() {
    assert_eq!(expr("5u3 + 2.0f32"), "(+ 5u3 2.0f32)");
    assert_eq!(expr("-1i8"), "(- 1i8)");
    let matched = "{(match x (1u8 => {}) (((.. 2u8 4u8)) => {}))}".replace("((.. 2u8 4u8))", "(.. 2u8 4u8)");
    assert_eq!(body("match x { 1u8 => {} 2u8..4u8 => {} }"), matched);
    assert_eq!(expr_errors("12px"), vec![ParseErrorKind::NumberSuffix]);
    assert_eq!(expr_errors("v0.4s"), vec![ParseErrorKind::NumberSuffix]);
    assert_eq!(
        errors("fn f() { match x { 1xy => {} } }"),
        vec![ParseErrorKind::NumberSuffix]
    );
}

/// Renders one instruction of a block for `isa`.
fn inst(isa: &str, src: &str) -> String {
    let rendered = body(&format!("asm {isa} {{ {src}; }}"));
    let prefix = format!("{{(asm {isa} [] ");
    rendered
        .strip_prefix(&prefix)
        .and_then(|s| s.strip_suffix(")}"))
        .expect("one block")
        .to_string()
}

// rule: 14.8.3
#[test]
fn x86_operands() {
    let x86 = |src: &str| inst("x86_64", src);
    assert_eq!(x86("crc32 crc, x"), "(crc32 crc x)");
    assert_eq!(x86("syscall"), "(syscall)");
    assert_eq!(x86("mov rax, (N as i64)"), "(mov rax (paren (as N i64)))");
    assert_eq!(
        x86("mov rax, [rdi + (rcx * 8) + 16]"),
        "(mov rax [(+ (+ rdi (paren (* rcx 8))) 16)])"
    );
    assert_eq!(x86("inc [rdi + 8]: u32"), "(inc [(+ rdi 8)]:u32)");
    assert_eq!(x86("mov rax, fs:[0]"), "(mov rax fs:[0])");
    assert_eq!(x86("lock add [rdi], 1"), "(lock add [rdi] 1)");
    assert_eq!(x86("rep movsb"), "(rep movsb)");
    assert_eq!(
        x86("vaddps zmm1{k1}{z}, zmm2, [rax]{1to16}"),
        "(vaddps zmm1{k1}{z} zmm2 [rax]{1to16})"
    );
    assert_eq!(
        x86("vaddps zmm1{k2}, zmm2, zmm3, {rn-sae}"),
        "(vaddps zmm1{k2} zmm2 zmm3 {rn-sae})"
    );
    // Mnemonics that are keywords of Hexlang.
    assert_eq!(x86("and rax, rbx"), "(and rax rbx)");
    assert_eq!(x86("not rax"), "(not rax)");
    assert_eq!(x86("in al, dx"), "(in al dx)");
    assert_eq!(x86("loop top"), "(loop top)");
}

// rule: 14.8.3
#[test]
fn arm_operands() {
    let arm = |src: &str| inst("arm", src);
    assert_eq!(arm("mrs primask, PRIMASK"), "(mrs primask PRIMASK)");
    assert_eq!(arm("orr r1, r1, (0xF << 20)"), "(orr r1 r1 (paren (<< 15 20)))");
    assert_eq!(arm("ldr r1, [r0 + 4]!"), "(ldr r1 [(+ r0 4)]!)");
    assert_eq!(arm("ldr r1, [r0], 4"), "(ldr r1 [r0] 4)");
    assert_eq!(arm("push {r4 - r7, lr}"), "(push {(- r4 r7) lr})");
    assert_eq!(arm("ldm r0!, {r1, pc}^"), "(ldm (! r0) {r1 pc}^)");
    assert_eq!(arm("add r0, r1, r2, lsl 3"), "(add r0 r1 r2 (lsl 3))");
    assert_eq!(arm("cpsid if"), "(cpsid if)");
    assert_eq!(arm("b.n done"), "(b.n done)");
    assert_eq!(arm("vadd.f32 s0, s1, s2"), "(vadd.f32 s0 s1 s2)");
    let a64 = |src: &str| inst("aarch64", src);
    assert_eq!(a64("add v0.4s, v1.4s, v2.4s"), "(add (. v0 4s) (. v1 4s) (. v2 4s))");
    assert_eq!(a64("ld2 {v0.16b, v1.16b}, [x0]"), "(ld2 {(. v0 16b) (. v1 16b)} [x0])");
    assert_eq!(a64("st1 {v0.s}[1], [x0]"), "(st1 {(. v0 s)}[1] [x0])");
    assert_eq!(a64("b.eq out"), "(b.eq out)");
    assert_eq!(a64("add x0, x1, w2, uxtw 2"), "(add x0 x1 w2 (uxtw 2))");
}

// rule: 14.8.3
#[test]
fn riscv_operands() {
    let riscv = |src: &str| inst("riscv64", src);
    assert_eq!(riscv("lw a0, [a1 + 8]"), "(lw a0 [(+ a1 8)])");
    assert_eq!(riscv("amoadd.w.aqrl a0, a1, [a2]"), "(amoadd.w.aqrl a0 a1 [a2])");
    assert_eq!(riscv("fence rw, w"), "(fence rw w)");
    assert_eq!(riscv("and a0, a1, a2"), "(and a0 a1 a2)");
}

// rule: 14.8.6
#[test]
fn asm_blocks() {
    assert_eq!(
        body("asm x86_64 [rax: mut ret, rdi: fd as i64, r11: _] { top: dec rcx; jnz top; }"),
        "{(asm x86_64 [rax: mut ret, rdi: (as fd i64), r11: _] top: (dec rcx) (jnz top))}"
    );
    assert_eq!(body("asm arm {} x"), "{(asm arm [] ) x}");
    assert_eq!(
        errors("fn f() { asm mips { add a, b; } x := 1; }"),
        vec![ParseErrorKind::UnknownIsa]
    );
    assert_eq!(
        errors("fn f() { asm arm { add r0 r1; mov r0, r1; } }"),
        vec![ParseErrorKind::Expected { expected: "`;`", found: tt![ident] }]
    );
    // An error in one operand is one error, and what follows still parses.
    assert_eq!(
        errors("fn f() { asm arm { ldr r0, [; mov r0, r1; } } fn g() { ) }").len(),
        2
    );
}

#[test]
fn every_prefix_of_the_new_syntax_terminates() {
    let src = "#![a]\nstatic S: T = 1; struct F('o, T: type('o)) where 'o.x: 'static { a: &'o T } union E { a, _ }\n\
               extern struct W; extern \"C\" { fn p(a: *own T, ...); static N: i32; }\n\
               #[unsafe(a(b))] unsafe fn f<'a: 'b>([[k]] x: &mut 'x.y T::{a, b.c}): some(I(J = K), 'x)!type(mut fn(A)) {\n\
               [a, ..mut r] := e else { return; }; errdefer |r| g(move |x| x +% 1); if mut v! := o {} @fmt(\"a\") { ( ) };\n\
               asm x86_64 [rax: mut b, rcx: _] { l: lock add fs:[rdi + 8]: u32, zmm1{k1}{z}, {rn-sae}; }\n\
               asm aarch64 { ld1 {v0.4s - v3.4s}[1], [x0 + 8]!; add x0, x1, lsl 2; }\n\
               quote { a $b $(c) $for d in e { f, } $if g { h } $else { i } } } @j() [[k]] fn l() {} @m::n { o };";
    parse_ok(src);
    for end in 0..=src.len() {
        let prefix = &src[..end];
        let mut interner = Interner::new();
        let lexed = tokenize(prefix, &mut interner).unwrap();
        let _ = parse(prefix, lexed, &mut interner);
    }
}

// rule: 3.5.1, 3.5.2
#[test]
fn where_a_brace_starts_a_struct_literal() {
    assert_eq!(expr("a::Grid(f32, 8) { x }"), "(lit (call (:: a Grid) f32 8) {x})");
    // A field or an index is no head, so the brace starts nothing.
    let found = tt!['{'];
    assert_eq!(
        expr_errors("a.b { x }"),
        vec![ParseErrorKind::Expected { expected: "`;`", found }]
    );
    assert_eq!(
        expr_errors("a[0] { x }")[0],
        ParseErrorKind::Expected { expected: "`;`", found }
    );
    assert_eq!(body("if x := s == Foo { a }"), "{(if (x := (== s Foo)) {a})}");
    parse_ok("fn f<T>(x: T): Foo where T::I: Num, T == Bar { x }");
    parse_ok("impl Show for Foo { } trait A is Bar { }");
    parse_ok("const F = |x: int|: Foo { x };");
}

// rule: 3.5.5, 3.5.6, 3.5.7, 3.5.11
#[test]
fn what_operators_and_jumps_take() {
    assert_eq!(
        body("return; return x; return -x; return .Red; return"),
        "{(return); (return x); (return (- x)); (return .Red); (return)}"
    );
    assert_eq!(expr("loop { break :a |x| x; }"), "(loop {(break :a (|x| x));})");
    assert_eq!(expr("*p as T"), "(as (* p) T)");
    assert_eq!(expr("opt!=x"), "(!= opt x)");
    assert_eq!(expr("?*mut T"), "(? (*mut T))");
    assert_eq!(expr("a * mutable"), "(* a mutable)");
    assert_eq!(expr("p as *mut [u8; 4]"), "(as p (*mut [u8; 4]))");
}

// rule: 3.5.9
#[test]
fn arms_that_need_no_comma() {
    assert_eq!(
        expr("match v { a => unsafe { 1 } b => comptime { 2 } c => l: loop {} d => 3 }"),
        "(match v (a => (unsafe {1})) (b => (comptime {2})) (c => (loop :l {})) (d => 3))"
    );
    assert_eq!(
        expr_errors("match v { a => @fmt(\"x\") b => 2 }"),
        vec![ParseErrorKind::Expected { expected: "`,`", found: tt![ident] }]
    );
}

// rule: 2.4.8, 9.9.5
#[test]
fn array_repeat_and_double_dereference() {
    assert_eq!(expr("[**p ** N]"), "[(* (* p)) ** N]");
    assert_eq!(expr("**mut T"), "(* (*mut T))");
    assert_eq!(expr("&**p"), "(& (* (* p)))");
    assert_eq!(expr("a * *b"), "(* a (* b))");
    assert_eq!(expr_errors("a ** b"), vec![ParseErrorKind::RepeatOutsideArray]);
    assert_eq!(expr_errors("[(a ** b)]"), vec![ParseErrorKind::RepeatOutsideArray]);
}

// rule: 2.2.2
#[test]
fn raw_is_a_word_only_before_union() {
    assert_eq!(body("raw := 1; raw + 1"), "{(decl raw = 1) (+ raw 1)}");
    assert_eq!(body("raw union W { a: u8 } raw"), "{(item union W) raw}");
    assert!(errors("#[builtin] pub fn raw<T>(p: T): *T;").is_empty());
}

// rule: 2.2.2, 5.3.2
#[test]
fn enum_is_reported_and_read_as_a_union() {
    assert_eq!(errors("enum(u8) E { a = 1, b }"), vec![ParseErrorKind::NoEnum]);
    assert_eq!(errors("const T = enum(u8) { a, b };"), vec![ParseErrorKind::NoEnum]);
}

// rule: 3.1.1, 5.3.2
#[test]
fn tag_values() {
    assert!(errors("union(u8) U { a = 1, b: f32, c = (A + 1) }").is_empty());
    assert_eq!(
        errors("union U { a: f32 = 1 }"),
        vec![ParseErrorKind::PayloadVariantValue]
    );
    assert_eq!(errors("raw union U { a = 1 }"), vec![ParseErrorKind::VariantValue]);
    // A variant is visible where its union is (spec 4.3.9).
    assert_eq!(
        errors("union U { pub a, pub(super) b: i32 } fn f(x: union { pub c }) {}"),
        vec![ParseErrorKind::VariantVisibility; 3]
    );
    assert_eq!(errors("raw union U { pub a: i32, b: f32 }"), vec![]);
    assert_eq!(errors("const T = union { a = 1 };"), vec![ParseErrorKind::VariantValue]);
}

// rule: 9.9.6
#[test]
fn the_rest_of_a_struct_literal() {
    assert_eq!(expr("Config { size: 4, ... }"), "(lit Config {size: 4, ...})");
    assert_eq!(expr("Config { size: 4, ...old, }"), "(lit Config {size: 4, (... old)})");
    assert_eq!(expr(".{ ... }"), "(lit . {...})");
    assert_eq!(expr(".{ ..., }"), "(lit . {...})");
    assert_eq!(expr_errors(".{ ..., a: 1 }"), vec![ParseErrorKind::DefaultNotLast]);
}

// rule: 9.11.10
#[test]
fn conditions_with_several_parts() {
    assert_eq!(
        body("if a! := o, b := (a + 1), mut c! := find(b), c > 2 { a }"),
        "{(if ((! a) := o), (b := (paren (+ a 1))), (mut (! c) := (call find b)), (> c 2) {a})}"
    );
    assert_eq!(body("while x, y { }"), "{(while x, y {})}");
    assert_eq!(body("if x := a and b { }"), "{(if (x := (and a b)) {})}");
}

// rule: 9.12.16, 9.12.17
#[test]
fn comptime_patterns() {
    assert_eq!(body("match x { comptime t => t }"), "{(match x (comptime t => t))}");
    assert_eq!(
        body("match s { .empty => 0, .{ comptime t: x } if g => x, U { comptime t: _ } => 1 }"),
        "{(match s (.empty => 0) ((pat . {comptime t: x}) if g => x) ((pat U {comptime t: _}) => 1))}"
    );
    for src in [
        "match x { comptime a | .b => 0 }",
        "match x { comptime a! => 0 }",
        "match x { .{ comptime a: x }! => 0 }",
        "match x { (comptime a) => 0 }",
        "match x { .{ f: .{ comptime a: x } } => 0 }",
        "match x { .a | comptime b => 0 }",
        "for comptime a in xs {}",
    ] {
        assert_eq!(
            errors(&format!("fn f() {{ {src} }}")),
            vec![ParseErrorKind::ComptimePattern],
            "{src}"
        );
    }
}
