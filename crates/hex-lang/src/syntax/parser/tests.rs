use super::*;
use crate::syntax::lexer::{LexErrorKind, tokenize};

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
            Lit::Float(_) => format!("{:?}", lit.float_value().expect("float")),
            Lit::Str(symbol) => format!("{:?}", self.interner.resolve(symbol)),
            Lit::Char(c) => format!("{c:?}"),
            Lit::Bool(b) => b.to_string(),
            Lit::Null => "null".to_string(),
        }
    }

    fn un_op(op: UnOp) -> &'static str {
        match op {
            UnOp::Neg => "-",
            UnOp::BitNot => "~",
            UnOp::Not => "not",
            UnOp::Deref => "*",
            UnOp::RawPtr => "*raw",
            UnOp::Optional => "?",
            UnOp::Ref => "&",
            UnOp::RefMut => "&mut",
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

    fn cond(&self, cond: Cond) -> String {
        match cond {
            Cond::Expr(e) => self.expr(e),
            Cond::Let { mutable, pat, value } => {
                format!(
                    "({} {} {})",
                    if mutable { "var" } else { "let" },
                    self.pat(pat),
                    self.expr(value)
                )
            }
        }
    }

    fn param(&self, param: &Param) -> String {
        let comptime = if param.comptime { "comptime " } else { "" };
        match param.ty {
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
                    (Some(name), None) => format!("{vis}{}", self.name(name)),
                    (None, Some(ty)) => format!("{vis}{}", self.expr(ty)),
                    (None, None) => "?".to_string(),
                }
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn variants(&self, variants: &[Variant]) -> String {
        variants
            .iter()
            .map(|v| match v.value {
                Some(value) => format!("{} = {}", self.name(v.name), self.expr(value)),
                None => self.name(v.name),
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn expr(&self, id: ExprId) -> String {
        match &self.ast[id].kind {
            ExprKind::Lit(lit) => self.lit(*lit),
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
            ExprKind::Unwrap(e) => format!("(! {})", self.expr(*e)),
            ExprKind::StructLit { ty, fields } => {
                let ty = ty.map_or_else(|| ".".to_string(), |t| self.expr(t));
                let fields: Vec<String> = self
                    .ast
                    .list(*fields)
                    .iter()
                    .map(|f| match f {
                        FieldInit::Named { name, value } => format!("{}: {}", self.name(*name), self.expr(*value)),
                        FieldInit::Positional(value) => self.expr(*value),
                    })
                    .collect();
                format!("(lit {} {{{}}})", ty, fields.join(", "))
            }
            ExprKind::EnumLit(name) => format!(".{}", self.name(*name)),
            ExprKind::Array(elems) => format!("[{}]", self.list(self.ast.list(*elems))),
            ExprKind::ArrayRepeat { elem, len } => format!("[{}; {}]", self.expr(*elem), self.expr(*len)),
            ExprKind::Unary { op, operand } => format!("({} {})", Self::un_op(*op), self.expr(*operand)),
            ExprKind::Binary { op, lhs, rhs } => {
                format!("({} {} {})", Self::bin_op(*op), self.expr(*lhs), self.expr(*rhs))
            }
            ExprKind::Is { lhs, rhs, fact: false } => format!("(is {} {})", self.expr(*lhs), self.expr(*rhs)),
            ExprKind::Is { lhs, rhs, fact: true } => format!("(: {} {})", self.expr(*lhs), self.expr(*rhs)),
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
            ExprKind::Closure { params, ret, body } => {
                let params: Vec<String> = self.ast.list(*params).iter().map(|p| self.param(p)).collect();
                match ret {
                    Some(ret) => format!("(|{}|: {} {})", params.join(", "), self.expr(*ret), self.expr(*body)),
                    None => format!("(|{}| {})", params.join(", "), self.expr(*body)),
                }
            }
            ExprKind::FnType { params, ret } => {
                format!("(fn ({}) {})", self.list(self.ast.list(*params)), self.opt(*ret))
            }
            ExprKind::StructType { fields } => format!("(struct {{{}}})", self.fields(self.ast.list(*fields))),
            ExprKind::UnionType { fields } => format!("(union {{{}}})", self.fields(self.ast.list(*fields))),
            ExprKind::EnumType { backing, variants } => {
                format!(
                    "(enum {} {{{}}})",
                    self.opt(*backing),
                    self.variants(self.ast.list(*variants))
                )
            }
            ExprKind::TypeType { bounds } => match bounds {
                Some(bounds) => format!("(type {})", self.list(self.ast.list(*bounds))),
                None => "type".to_string(),
            },
            ExprKind::Error => "<error>".to_string(),
        }
    }

    fn pat(&self, id: PatId) -> String {
        match &self.ast[id].kind {
            PatKind::Wild => "_".to_string(),
            PatKind::Bind { name, mutable } => {
                if *mutable {
                    format!("var {}", self.name(*name))
                } else {
                    self.name(*name)
                }
            }
            PatKind::Lit(e) | PatKind::Path(e) => self.expr(*e),
            PatKind::Range { start, end, inclusive } => {
                format!(
                    "({} {} {})",
                    if *inclusive { "..=" } else { ".." },
                    self.expr(*start),
                    self.expr(*end)
                )
            }
            PatKind::Struct { ty, fields, rest } => {
                let ty = ty.map_or_else(|| ".".to_string(), |t| self.expr(t));
                let mut parts: Vec<String> = self
                    .ast
                    .list(*fields)
                    .iter()
                    .map(|f| match f {
                        FieldPat::Named { name, pat } => format!("{}: {}", self.name(*name), self.pat(*pat)),
                        FieldPat::Positional(pat) => self.pat(*pat),
                    })
                    .collect();
                if *rest {
                    parts.push("..".to_string());
                }
                format!("(pat {} {{{}}})", ty, parts.join(", "))
            }
            PatKind::EnumVariant(name) => format!(".{}", self.name(*name)),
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
            StmtKind::Let { mutable, pat, ty, value, otherwise } => {
                let mut out = format!("({} {}", if mutable { "var" } else { "let" }, self.pat(pat));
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
            StmtKind::Expr { expr, semi } => {
                if semi {
                    format!("{};", self.expr(expr))
                } else {
                    self.expr(expr)
                }
            }
            StmtKind::Item(item) => format!("(item {})", self.item_name(item)),
            StmtKind::Defer(expr) => format!("(defer {})", self.expr(expr)),
        }
    }

    fn item_name(&self, id: ItemId) -> String {
        match &self.ast[id].kind {
            ItemKind::Fn(decl) => format!("fn {}", self.name(decl.name)),
            ItemKind::Struct(decl) => format!("struct {}", self.name(decl.name)),
            ItemKind::Union(decl) => format!("union {}", self.name(decl.name)),
            ItemKind::Enum(decl) => format!("enum {}", self.name(decl.name)),
            ItemKind::Trait(decl) => format!("trait {}", self.name(decl.name)),
            ItemKind::Impl(_) => "impl".to_string(),
            ItemKind::Const(decl) => format!("const {}", self.name(decl.name)),
            ItemKind::Use(_) => "use".to_string(),
            ItemKind::Mod(decl) => format!("mod {}", self.name(decl.name)),
        }
    }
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
    let lexed = tokenize(src).expect("test sources are small");
    assert!(lexed.errors.is_empty(), "lex errors: {:?}", lexed.errors);
    let mut interner = Interner::new();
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
    assert_eq!(expr("null"), "null");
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
        expr_errors("&static T"),
        vec![ParseErrorKind::Expected { expected: "expression", found: tt![static] }]
    );
    assert_eq!(expr("*raw u8"), "(*raw u8)");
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
    assert_eq!(expr("opt!"), "(! opt)");
    assert_eq!(expr("opt!.field"), "(. (! opt) field)");
    assert_eq!(expr("f()!"), "(! (call f))");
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
    assert_eq!(body("let f = pick<int>;"), "{(let f = (inst pick <int>))}");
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
    assert_eq!(expr("[0; 16]"), "[0; 16]");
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
    assert_eq!(expr("enum(u8) { X, Y = 3 }"), "(enum u8 {X, Y = 3})");
    assert_eq!(expr("enum { X }"), "(enum _ {X})");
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
    assert_eq!(expr("|var x| x"), "(|var x| x)");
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
        expr("if let v! = find(id) { v } else { 0 }"),
        "(if (let (! v) (call find id)) {v} {0})"
    );
    assert_eq!(expr("if var x = y { x }"), "(if (var x y) {x})");
    assert_eq!(
        body("while var item! = queue.pop() { use_it(item); }"),
        "{(while (var (! item) (call (. queue pop))) {(call use_it item);})}"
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
    assert_eq!(expr("{ let x = 1; x }"), "{(let x = 1) x}");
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
    assert_eq!(pat("var x"), "var x");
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
    assert_eq!(pat(".{ var x, y }"), "(pat . {var x, y})");
    assert_eq!(pat(".{ a, b }"), "(pat . {a, b})");
    assert_eq!(pat("a::B { c }"), "(pat (:: a B) {c})");
    assert_eq!(pat("v!"), "(! v)");
    assert_eq!(pat(".{ a, b }!"), "(! (pat . {a, b}))");
    assert_eq!(pat("null"), "null");
    assert_eq!(pat("true | false"), "(| true false)");
    assert_eq!(pat("(a | b)!"), "(! (| a b))");
    assert_eq!(pat(".{ running: .{ timer } }"), "(pat . {running: (pat . {timer})})");
}

#[test]
fn statements() {
    assert_eq!(
        body("let x = 1; var y: int = 2; let z;"),
        "{(let x = 1) (var y: int = 2) (let z)}"
    );
    assert_eq!(body("let .{ quot, rem } = t;"), "{(let (pat . {quot, rem}) = t)}");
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
    assert_eq!(body("enum(u8) E { A } enum(u8) { B }"), "{(item enum E) (enum u8 {B})}");
    assert_eq!(body("comptime { 1 } 2"), "{(comptime {1}) 2}");
    assert_eq!(body("comptime for f in fs {} - 1"), "{(comptime (for f fs {})) (- 1)}");
    assert_eq!(
        errors("fn f() { a b }"),
        vec![ParseErrorKind::Expected { expected: "`;`", found: tt![ident] }]
    );
}

#[test]
fn functions() {
    let parsed = parse_ok(
        "pub fn clamp<T: type(Ord), U>(x: T, comptime N: int, .{ a, b }: Pair, var y: int): T where T is type(Copy), U is type { x }",
    );
    let item = parsed.item(0);
    assert_eq!(item.vis, Visibility::Pub);
    let ItemKind::Fn(decl) = &item.kind else { panic!() };
    let p = parsed.printer();
    assert_eq!(parsed.name(decl.name), "clamp");
    assert_eq!(decl.generics.len(), 2);
    assert_eq!(p.opt(parsed.out.ast.list(decl.generics)[0].kind), "(type Ord)");
    assert_eq!(parsed.out.ast.list(decl.generics)[1].kind, None);
    let params: Vec<String> = parsed
        .out
        .ast
        .list(decl.params)
        .iter()
        .map(|param| p.param(param))
        .collect();
    assert_eq!(
        params,
        vec!["x: T", "comptime N: int", "(pat . {a, b}): Pair", "var y: int"]
    );
    assert_eq!(p.opt(decl.ret), "T");
    assert_eq!(
        p.list(parsed.out.ast.list(decl.preds)),
        "(is T (type Copy)) (is U type)"
    );
    assert_eq!(p.block(decl.body.as_ref().unwrap()), "{x}");

    // `P: K` in a `where` states a fact; `==` stays an ordinary comparison.
    let parsed = parse_ok("fn f<I, J>(a: I, b: J) where I::Item: type(Ord), J::Item == I::Item {}");
    let ItemKind::Fn(decl) = &parsed.item(0).kind else { panic!() };
    assert_eq!(
        parsed.printer().list(parsed.out.ast.list(decl.preds)),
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
        errors("fn f(comptime var x: int) {}"),
        vec![ParseErrorKind::ComptimeVarParam]
    );
    assert_eq!(
        errors("fn f(comptime .{ a, var b }: P) {}"),
        vec![ParseErrorKind::ComptimeVarParam]
    );
    assert_eq!(errors("fn f() -> int {}"), vec![ParseErrorKind::ArrowReturnType]);
}

#[test]
fn generic_params_split_closing_angles() {
    let parsed =
        parse_ok("fn apply<F: type(fn(int): int)>(f: F, x: int): int { f(x) } impl<T: List(List(T))> X for Y {}");
    let ItemKind::Fn(decl) = &parsed.item(0).kind else { panic!() };
    assert_eq!(
        parsed.printer().opt(parsed.out.ast.list(decl.generics)[0].kind),
        "(type (fn (int) int))"
    );
    let parsed = parse_ok("fn f<N: int>() {} fn g<A, B: List(A)>() {}");
    assert_eq!(parsed.out.ast.root.len(), 2);
}

#[test]
fn structs_unions_and_enums() {
    let parsed = parse_ok(
        "/// A grid.\nstruct Grid(T: type, W: int, H: int) where T is type(Copy) {\n    /// Cells.\n    pub cells: [T; W * H],\n}\n\
         struct P { int, int }\n\
         union State { running: struct { timer: float }, idle }\n\
         enum(u8) Key { Up = 1, Down, /// Left.\n Left }\n\
         enum Color { Red, Green, Blue }",
    );
    let p = parsed.printer();
    let grid = parsed.item(0);
    assert_eq!(grid.docs.len(), 1);
    let ItemKind::Struct(decl) = &grid.kind else { panic!() };
    assert_eq!(decl.params.len(), 3);
    assert_eq!(p.expr(parsed.out.ast.list(decl.params)[1].ty), "int");
    assert_eq!(p.list(parsed.out.ast.list(decl.preds)), "(is T (type Copy))");
    assert_eq!(p.fields(parsed.out.ast.list(decl.fields)), "pub cells: [T; (* W H)]");
    assert_eq!(parsed.out.ast.list(decl.fields)[0].docs.len(), 1);
    let ItemKind::Struct(tuple) = &parsed.item(1).kind else { panic!() };
    assert_eq!(p.fields(parsed.out.ast.list(tuple.fields)), "int, int");
    let ItemKind::Union(state) = &parsed.item(2).kind else { panic!() };
    assert_eq!(
        p.fields(parsed.out.ast.list(state.fields)),
        "running: (struct {timer: float}), idle"
    );
    let ItemKind::Enum(key) = &parsed.item(3).kind else { panic!() };
    assert_eq!(p.opt(key.backing), "u8");
    assert_eq!(p.variants(parsed.out.ast.list(key.variants)), "Up = 1, Down, Left");
    assert_eq!(parsed.out.ast.list(key.variants)[2].docs.len(), 1);
    let ItemKind::Enum(color) = &parsed.item(4).kind else { panic!() };
    assert_eq!(color.backing, None);

    assert_eq!(errors("struct S { a: int, int }"), vec![ParseErrorKind::MixedFields]);
    assert!(errors("union U { int }").is_empty());
    assert_eq!(errors("union U { *T }"), vec![ParseErrorKind::UnnamedUnionField]);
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
    assert_eq!(p.list(parsed.out.ast.list(show.preds)), "(is T (type Show))");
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
    assert!(matches!(args[0], AttrArg::Name(name) if parsed.name(name) == "vec_push"));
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
    assert_eq!(errors("let x = 1;"), vec![ParseErrorKind::LocalAtModuleLevel]);
    assert_eq!(errors("var X = 0;"), vec![ParseErrorKind::LocalAtModuleLevel]);
}

#[test]
fn doc_comments() {
    let parsed = parse_ok("/// One.\n/// Two.\n#[builtin]\n/// Three.\npub fn s();");
    assert_eq!(parsed.item(0).docs.len(), 3);
    assert_eq!(
        errors("fn f() { /// Not an item.\n let x = 1; }"),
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
    let parsed = parse_src("fn a() { let x = ; } fn b() {} struct S { a: } fn c() {}");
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
    let src = "const X = 12px;";
    let lexed = tokenize(src).unwrap();
    let mut interner = Interner::new();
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
    let names: Vec<&str> = parsed
        .out
        .ast
        .list(map.params)
        .iter()
        .map(|param| parsed.name(param.name))
        .collect();
    assert_eq!(names, ["K", "V"]);
    assert_eq!(p.expr(parsed.out.ast.list(map.params)[1].ty), "type");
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

enum Color { Red, Green, Blue }
enum(u8) Key { Up = 1, Down, Left, Right }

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
fn zeros(comptime N: int): [f32; N] { [0.0; N] }
struct Matrix(R: int, C: int) { data: [f32; R * C] }
fn mul<R: int, K: int, C: int>(a: &Matrix(R, K), b: &Matrix(K, C)): Matrix(R, C) { make() }
fn Pair(T: type): type { struct { a: T, b: T } }
fn apply<F: type(fn(int): int)>(f: F, x: int): int { f(x) }
fn divmod(a: int, b: int): struct { int, int } { .{ a / b, a % b } }
fn concat<T, N: int, M: int>(a: [T; N], b: [T; M]): [T; N + M] { a ++ b }

struct Token { id: int }
impl Move for Token {}
fn close(f: File): ?Error { null }
#[builtin] fn draw(x: f32);
#[intrinsic(vec_push)] fn push(v: &mut List(T), x: T);

fn main() {
    let header: [u8; 4] = [0x7F, 'E' as u8, 'L' as u8, 'F' as u8];
    let packet = header ++ payload ++ [0; 2];
    max(3, 4);
    max<f32>(1.0, 2.0);
    zeros(8);
    let p: Vec2 = .{ x: 1.0, y: 2.0 };
    let c: Color = .Red;
    let s: State = .{ idle };
    let e = @alloc(Vec2 { x: 0.0, y: 0.0 });
    let q = Vec2 { x: 1.0, y };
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
        null => {},
    }
    if let v! = find(id) { use_it(v); } else { fail(); }
    while var item! = queue.pop() { handle(item); }
    let bytes = try load(path);
    let bytes = load(path) catch |e| fallback(e);
    let bytes = load(path) catch empty();
    let value = opt or return;
    let mapped = opt?.field;
    let scale = 2.0;
    let f = |x: f32| x * scale;
    let g = |a: int, b: int|: int { a + b };
    let t = divmod(7, 2);
    let q2 = t.0;
    let .{ quot, rem } = t;
    comptime if T is type(Copy) { copy(x); } else { move_it(x); }
    comptime { setup(); }
    comptime for f in @type_info(T).struct_type!.fields {
        out.write(f.name);
    }
    outer: for row in rows {
        for cell in row {
            if cell.skip { continue :outer; }
            if cell.found { break :outer cell; }
        }
    }
    loop { if done { break result; } }
    var shapes: List(&mut any(Draw)) = List::new();
    shapes.push(@alloc(Circle { r: 1.0 }));
    for s in &shapes { s.draw(); }
    var handlers: List(&mut any(fn(&Event): void)) = List::new();
    handlers.push(@alloc(|e: &Event| log(e)));
    unsafe {
        let p: *raw u8 = raw_addr();
    }
    let x = (x.f)(args);
    if x & MASK == 0 { clear(); }
    let r = &mut v[0];
    let found: ?&Circle = shape.cast(Circle);
    @swap(&mut a, &mut b);
}
"#,
    );
}

#[test]
fn every_prefix_of_a_program_terminates() {
    let src = "#[intrinsic(s, 1)] pub struct S(T: type) where T is type { a: [T; 3], }\n\
               fn f<T: type(Ord)>(x: T, |y: int|: int { y }): T { match x { .{ a, .. }! | v! if a < b => { x?.y!.0 } _ => @alloc(S { a }) catch |e| try g<int>(e) } }\n\
               impl<T> Ord for List(T) { const N: int = 1; } use a::{b, c as d}; trait Q is type(Eq) { fn q(a: &Self): Self; }\n\
               fn h() { outer: for i in 0..=n { while let v! = q.pop() { break :outer v; } } let .{ x, y } = p; var z = |a| a ++ [1; 2]; }";
    for end in 0..=src.len() {
        if !src.is_char_boundary(end) {
            continue;
        }
        let prefix = &src[..end];
        let lexed = tokenize(prefix).unwrap();
        let mut interner = Interner::new();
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

#[test]
fn format_strings() {
    let body_errors = |src: &str| errors(&format!("fn f() {{ {src} }}"));
    // Valid format strings expand without errors.
    for src in [
        r#"@print("plain");"#,
        r#"@println("{x} and {y:>5} {z:?} {{}}");"#,
        r#"let s = @format("{a::b} {f(1, 2):08.3} {'}'} {.{ a: 1 }.a:<4}");"#,
        r#"@print("{x:*^+#012.3x}");"#,
    ] {
        assert_eq!(body_errors(src), [], "{src}");
    }
    assert_eq!(
        body_errors(r#"@print("a } b");"#),
        [ParseErrorKind::UnmatchedFormatBrace]
    );
    assert_eq!(
        body_errors(r#"@print("a { b");"#),
        [ParseErrorKind::UnclosedFormatPiece]
    );
    assert_eq!(body_errors(r#"@print("{}");"#), [ParseErrorKind::EmptyFormatPiece]);
    assert_eq!(
        body_errors(r#"@print("{f(\"a\")}");"#),
        [ParseErrorKind::QuoteInFormatPiece]
    );
    for spec in [
        "{x:q}",
        "{x:5.}",
        "{x:>>>}",
        "{x:5x?}",
        "{x:99999999999999999999}",
        "{x:.99999999999999999999}",
    ] {
        assert_eq!(
            body_errors(&format!(r#"@print("{spec}");"#)),
            [ParseErrorKind::InvalidFormatSpec],
            "{spec}"
        );
    }
    assert_eq!(
        body_errors(r#"@print("{x y}");"#),
        [ParseErrorKind::Expected { expected: "`:` or `}`", found: tt![ident] }]
    );
    assert_eq!(
        body_errors(r#"@print(x);"#),
        [ParseErrorKind::Expected {
            expected: "a format string literal",
            found: tt![ident]
        }]
    );
    assert_eq!(
        body_errors(r#"@print("{x $ y}");"#),
        [ParseErrorKind::InFormatPiece(LexErrorKind::UnexpectedChar('$'))]
    );
    // A piece splits its own tokens: the `&&` split in the piece is not
    // put back into the file's tokens when the `<` before the format
    // string turns out to be a comparison.
    let parsed = body(r#"a < @format("{((((((((((&&x))))))))))}") + 1;"#);
    assert!(parsed.contains("formatter"), "{parsed}");
}

#[test]
fn concat_assign_is_reported() {
    assert_eq!(errors("fn f() { a ++= b; }"), vec![ParseErrorKind::ConcatAssign]);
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
    assert_eq!(errors("fn f() { let v = o?; }"), vec![ParseErrorKind::PostfixQuestion]);
}

// rule: 9.2.6
#[test]
fn let_else_takes_a_block_after_the_value() {
    assert_eq!(
        expr("{ let v! = o else { return; }; v }"),
        "{(let (! v) = o else {(return);}) v}"
    );
    assert_eq!(
        expr("{ var .{ a } = (if c { x } else { y }) else { break; }; }"),
        "{(var (pat . {a}) = (paren (if c {x} {y})) else {(break);})}"
    );
}

// rule: 9.2.6
#[test]
fn a_let_else_value_cannot_end_in_a_brace() {
    assert_eq!(
        errors("fn f() { let v = if c { x } else { y } else { return; }; }"),
        vec![ParseErrorKind::LetElseBrace]
    );
    assert_eq!(
        errors("fn f() { let v = S { a: 1 } else { return; }; }"),
        vec![ParseErrorKind::LetElseBrace]
    );
}

#[test]
fn only_blocks_are_unsafe() {
    assert_eq!(errors("unsafe fn f() {}"), vec![ParseErrorKind::UnsafeItem]);
    assert_eq!(errors("unsafe impl K for S {}"), vec![ParseErrorKind::UnsafeItem]);
}
